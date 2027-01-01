"""Exact economics, Taiwan Lottery taxation, EV, and break-even probabilities."""

from __future__ import annotations

from math import comb
from typing import Dict, Optional

BET_COST = 25

# Official Taiwan Lottery rules for 39 樂合彩 and 49 樂合彩
# Prizes > NT$2,000 per winning bet are subject to 20% withholding income tax.
# Cash payouts > NT$2,000 are additionally subject to 0.4% stamp duty (印花稅);
# check/transfer payouts are exempt from stamp duty.
TAX_THRESHOLD = 2000
INCOME_TAX_RATE = 0.20
CASH_STAMP_DUTY_RATE = 0.004

GAME_RULES: Dict[tuple[int, int], dict] = {
    (39, 2): {"name": "39 樂合彩 二合", "v": 39, "p": 5, "k": 2, "gross_prize": 1125, "turan_exact": 171, "kns_lb": 171},
    (39, 3): {"name": "39 樂合彩 三合", "v": 39, "p": 5, "k": 3, "gross_prize": 11250, "turan_exact": None, "kns_lb": 1875, "cond_lb": 2100},
    (39, 4): {"name": "39 樂合彩 四合", "v": 39, "p": 5, "k": 4, "gross_prize": 212500, "turan_exact": None, "kns_lb": 21740},
    (49, 2): {"name": "49 樂合彩 二合", "v": 49, "p": 6, "k": 2, "gross_prize": 1250, "turan_exact": 216, "kns_lb": 216},
    (49, 3): {"name": "49 樂合彩 三合", "v": 49, "p": 6, "k": 3, "gross_prize": 12500, "turan_exact": None, "kns_lb": 2279},
    (49, 4): {"name": "49 樂合彩 四合", "v": 49, "p": 6, "k": 4, "gross_prize": 200000, "turan_exact": None, "kns_lb": 22331},
}


def net_prize_per_bet(gross_prize: int, cash_payout: bool = True) -> dict:
    """Compute exact tax breakdown and net payout per winning bet."""
    if gross_prize <= TAX_THRESHOLD:
        income_tax = 0
        stamp_duty = 0
    else:
        income_tax = int(round(gross_prize * INCOME_TAX_RATE))
        stamp_duty = int(round(gross_prize * CASH_STAMP_DUTY_RATE)) if cash_payout else 0
    net = gross_prize - income_tax - stamp_duty
    return {
        "gross_prize": gross_prize,
        "taxable": gross_prize > TAX_THRESHOLD,
        "income_tax": income_tax,
        "stamp_duty": stamp_duty,
        "net_prize": net,
        "payout_type": "cash" if cash_payout else "non_cash_check",
    }


def evaluate_economics(
    game: int,
    pick: int,
    num_bets: int,
    hits_histogram: Optional[Dict[str, int]] = None,
) -> dict:
    """Compute full cost, payout, tax, EV, ROI, and exact break-even probabilities."""
    rule = GAME_RULES[(game, pick)]
    v, p, k = rule["v"], rule["p"], rule["k"]
    gross = rule["gross_prize"]
    cash_tax = net_prize_per_bet(gross, cash_payout=True)
    check_tax = net_prize_per_bet(gross, cash_payout=False)

    total_cost = num_bets * BET_COST
    total_draws = comb(v, p)
    win_prob_single = comb(p, k) / total_draws

    # Expected number of winning bets per draw is exact by linearity of expectation:
    expected_hits = num_bets * comb(v - k, p - k) / total_draws
    ev_gross = expected_hits * gross
    ev_net_cash = expected_hits * cash_tax["net_prize"]
    ev_net_check = expected_hits * check_tax["net_prize"]

    # Winning bets required to break even (net >= total_cost)
    from math import ceil

    be_hits_gross = ceil(total_cost / gross)
    be_hits_cash = ceil(total_cost / cash_tax["net_prize"])
    be_hits_check = ceil(total_cost / check_tax["net_prize"])

    res = {
        "game": game,
        "pick": pick,
        "name": rule["name"],
        "bet_cost": BET_COST,
        "num_bets": num_bets,
        "total_cost": total_cost,
        "single_bet_win_prob": win_prob_single,
        "single_bet_ev_gross": win_prob_single * gross,
        "single_bet_ev_net_cash": win_prob_single * cash_tax["net_prize"],
        "cash_payout": cash_tax,
        "check_payout": check_tax,
        "expected_hits_per_draw": expected_hits,
        "ev_gross": ev_gross,
        "ev_net_cash": ev_net_cash,
        "ev_net_check": ev_net_check,
        "expected_loss_cash": total_cost - ev_net_cash,
        "rtp_gross": ev_gross / total_cost,
        "rtp_net_cash": ev_net_cash / total_cost,
        "rtp_net_check": ev_net_check / total_cost,
        "break_even_hits_gross": be_hits_gross,
        "break_even_hits_cash": be_hits_cash,
        "break_even_hits_check": be_hits_check,
    }

    if hits_histogram is not None:
        hist_int = {int(h): int(cnt) for h, cnt in hits_histogram.items()}
        assert sum(hist_int.values()) == total_draws
        be_draws_gross = sum(c for h, c in hist_int.items() if h >= be_hits_gross)
        be_draws_cash = sum(c for h, c in hist_int.items() if h >= be_hits_cash)
        be_draws_check = sum(c for h, c in hist_int.items() if h >= be_hits_check)
        min_h = min(hist_int.keys())
        max_h = max(hist_int.keys())
        res.update({
            "guaranteed_min_hits": min_h,
            "max_hits": max_h,
            "guaranteed_min_net_cash": min_h * cash_tax["net_prize"],
            "guaranteed_min_profit_cash": min_h * cash_tax["net_prize"] - total_cost,
            "max_net_cash": max_h * cash_tax["net_prize"],
            "max_profit_cash": max_h * cash_tax["net_prize"] - total_cost,
            "break_even_draws_gross": be_draws_gross,
            "break_even_prob_gross": be_draws_gross / total_draws,
            "break_even_draws_cash": be_draws_cash,
            "break_even_prob_cash": be_draws_cash / total_draws,
            "break_even_draws_check": be_draws_check,
            "break_even_prob_check": be_draws_check / total_draws,
            "total_draws": total_draws,
        })
    return res
