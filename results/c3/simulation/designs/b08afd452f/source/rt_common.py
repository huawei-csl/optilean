"""Shared pieces of the noc_router candidates: the frozen port list."""
from __future__ import annotations

from dataclasses import dataclass

from spire import IORecord, Input, Output, UInt

MODULE = "noc_router"


@dataclass(frozen=True)
class RouterCfg:
    a: int = 4       # address width
    dw: int = 16     # read word
    yw: int = 44     # write word
    hop: int = 2     # hop tag


def io_record(cfg: RouterCfg) -> IORecord:
    a, dw, yw, h = cfg.a, cfg.dw, cfg.yw, cfg.hop
    return IORecord(
        c_rda_req=Input(UInt(1)), c_rda_addr=Input(UInt(a)), c_rdw_req=Input(UInt(1)), c_rdw_addr=Input(UInt(a)),
        c_wr_valid=Input(UInt(1)), c_wr_addr=Input(UInt(a)), c_wr_data=Input(UInt(yw)),
        c_rda_valid=Output(UInt(1)), c_rda_data=Output(UInt(dw)), c_rdw_valid=Output(UInt(1)),
        c_rdw_data=Output(UInt(dw)), c_wr_ready=Output(UInt(1)),
        xq_i_valid=Input(UInt(1)), xq_i_hop=Input(UInt(h)), xq_i_addr=Input(UInt(a)),
        xq_o_valid=Output(UInt(1)), xq_o_hop=Output(UInt(h)), xq_o_addr=Output(UInt(a)),
        xr_i_valid=Input(UInt(1)), xr_i_hop=Input(UInt(h)), xr_i_data=Input(UInt(dw)),
        xr_o_valid=Output(UInt(1)), xr_o_hop=Output(UInt(h)), xr_o_data=Output(UInt(dw)),
        wq_i_valid=Input(UInt(1)), wq_i_hop=Input(UInt(h)), wq_i_addr=Input(UInt(a)),
        wq_o_valid=Output(UInt(1)), wq_o_hop=Output(UInt(h)), wq_o_addr=Output(UInt(a)),
        wr_i_valid=Input(UInt(1)), wr_i_hop=Input(UInt(h)), wr_i_data=Input(UInt(dw)),
        wr_o_valid=Output(UInt(1)), wr_o_hop=Output(UInt(h)), wr_o_data=Output(UInt(dw)),
        yw_i_valid=Input(UInt(1)), yw_i_hop=Input(UInt(h)), yw_i_addr=Input(UInt(a)), yw_i_data=Input(UInt(yw)),
        yw_o_valid=Output(UInt(1)), yw_o_hop=Output(UInt(h)), yw_o_addr=Output(UInt(a)), yw_o_data=Output(UInt(yw)),
    )
