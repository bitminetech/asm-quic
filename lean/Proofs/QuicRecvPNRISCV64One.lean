import Proofs.QuicRecvPNRISCV64Registers
import Proofs.QuicRecvPNRISCV64Memory

noncomputable section
namespace Quic.RecvPN.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 1600000

structure AtSite (l : Load .linuxRV) (g : Guest) (image : Image) (off : Nat) (s : RAMMachine) : Prop where
  frame : CallFrame g s
  pc : s.regs.get? .PC = some (addr (image.base l) off)

def afterRegister (r : GPR) (s : RAMMachine) (pc : Address) (width : Nat) (value : Address) : RAMMachine :=
  put (r.set (stage s pc width) value) .PC (addr pc width)

def afterStore (g : Guest) (s : RAMMachine) (pc : Address) (width : Nat) (address value : Address) : RAMMachine :=
  put (patchWord (stage s pc width) (g.physicalAt address) value) .PC (addr pc width)

theorem nextAfterRegister {s : RAMMachine} {r : GPR} {pc : Address} {width : Nat} {value : Address}
    (dst : r.reg ≠ .nextPC) :
    (r.set (stage s pc width) value).regs.get? .nextPC = some (addr pc width) :=
  (read_put_other _ _ _ _ (Ne.symm dst)).trans (read_put _ _ _)

theorem AtSite.afterRegister {l : Load .linuxRV} {g : Guest} {im : Image} {off width : Nat} {s : RAMMachine}
    (head : AtSite l g im off s) (r : GPR) (value : Address) (allowed : Transient r.reg) :
    AtSite l g im (off+width) (afterRegister r s (addr (im.base l) off) width value) := by
  refine ⟨finalFrame (framePut (stageFrame head.frame _ _) r.reg _ allowed) _, ?_⟩
  rw [RISCV64.afterRegister, read_put, addrPlus]

theorem AtSite.afterStore {l : Load .linuxRV} {g : Guest} {im : Image} {off width : Nat} {s : RAMMachine}
    (loaded : Loaded l g) (head : AtSite l g im off s) (a value : Address) (grant : MayWrite g a) :
    AtSite l g im (off+width) (afterStore g s (addr (im.base l) off) width a value) := by
  refine ⟨finalFrame (frameWord loaded (stageFrame head.frame _ _) grant value) _, ?_⟩
  rw [RISCV64.afterStore, read_put, addrPlus]

private def scalarOnly (i : instruction) : Prop :=
  match i with | .LOAD _ | .STORE _ => False | _ => True

theorem runRegister {l : Load .linuxRV} {g : Guest} {s : RAMMachine} {i : instruction} {width : Nat} {pc : Address}
    (decoded : Decoded l s pc width i) (r : GPR) (value : Address) (dst : r.reg ≠ .nextPC)
    (ordinary : scalarOnly i)
    (effect : (scalar i).run (stage s pc width) = .ok (.Retire_Success ()) (r.set (stage s pc width) value)) :
    Step l g s i (event pc width) (afterRegister r s pc width value) :=
  retireStep decoded.atPC rfl decoded.inside decoded.running decoded.fetched
    (observeScalar decoded.atPC ordinary) effect (nextAfterRegister dst)

theorem addiAt {l : Load .linuxRV} {g : Guest} {im : Image} {s : RAMMachine} {off width : Nat}
    (loaded : Loaded l g) (head : AtSite l g im off s)
    (src dst : GPR) (imm : BitVec 12) (value : Address)
    (known : src.has s value) (srcReg : src.reg ≠ .nextPC) (dstReg : dst.reg ≠ .nextPC)
    (site : off ∈ im.code.starts) (row : im.atInstruction off = some (width, .ITYPE (imm,src.number,dst.number,.ADDI))) :
    Fragment l g s [event (addr (im.base l) off) width] []
      (afterRegister dst s (addr (im.base l) off) width (value+sign_extend imm)) :=
  (runRegister (decodeSite loaded head.frame im off site head.pc row) dst _ dstReg True.intro
    (addiEffect imm (src.stageRead known srcReg) (dst.writes _ _))).fragment

theorem liAt {l : Load .linuxRV} {g : Guest} {im : Image} {s : RAMMachine} {off width : Nat}
    (loaded : Loaded l g) (head : AtSite l g im off s)
    (dst : GPR) (imm : BitVec 12) (dstReg : dst.reg ≠ .nextPC)
    (site : off ∈ im.code.starts) (row : im.atInstruction off = some (width, .ITYPE (imm,.Regidx 0,dst.number,.ADDI))) :
    Fragment l g s [event (addr (im.base l) off) width] []
      (afterRegister dst s (addr (im.base l) off) width (sign_extend imm)) := by
  apply Step.fragment (runRegister (decodeSite loaded head.frame im off site head.pc row) dst _ dstReg True.intro ?_)
  apply addiEffect imm (zeroRead _)
  simpa only [show (0 : Address) = 0#64 from rfl, BitVec.zero_add] using dst.writes (stage s (addr (im.base l) off) width) _

theorem addAt {l : Load .linuxRV} {g : Guest} {im : Image} {s : RAMMachine} {off width : Nat}
    (loaded : Loaded l g) (head : AtSite l g im off s)
    (lhs rhs dst : GPR) (a b : Address) (left : lhs.has s a) (right : rhs.has s b)
    (lhsReg : lhs.reg ≠ .nextPC) (rhsReg : rhs.reg ≠ .nextPC) (dstReg : dst.reg ≠ .nextPC)
    (site : off ∈ im.code.starts)
    (row : im.atInstruction off = some (width, .RTYPE (rhs.number,lhs.number,dst.number,.ADD))) :
    Fragment l g s [event (addr (im.base l) off) width] []
      (afterRegister dst s (addr (im.base l) off) width (a+b)) :=
  (runRegister (decodeSite loaded head.frame im off site head.pc row) dst _ dstReg True.intro
    (addEffect (lhs.stageRead left lhsReg) (rhs.stageRead right rhsReg) (dst.writes _ _))).fragment

theorem moveAt {l : Load .linuxRV} {g : Guest} {im : Image} {s : RAMMachine} {off width : Nat}
    (loaded : Loaded l g) (head : AtSite l g im off s)
    (src dst : GPR) (a : Address) (known : src.has s a)
    (srcReg : src.reg ≠ .nextPC) (dstReg : dst.reg ≠ .nextPC)
    (site : off ∈ im.code.starts)
    (row : im.atInstruction off = some (width, .RTYPE (src.number,.Regidx 0,dst.number,.ADD))) :
    Fragment l g s [event (addr (im.base l) off) width] []
      (afterRegister dst s (addr (im.base l) off) width a) := by
  apply Step.fragment (runRegister (decodeSite loaded head.frame im off site head.pc row) dst _ dstReg True.intro ?_)
  apply addEffect (zeroRead _) (src.stageRead known srcReg)
  simpa only [show (0 : Address) = 0#64 from rfl, BitVec.zero_add] using dst.writes (stage s (addr (im.base l) off) width) _

theorem loadAt {l : Load .linuxRV} {g : Guest} {im : Image} {s : RAMMachine} {off width : Nat}
    (loaded : Loaded l g) (head : AtSite l g im off s)
    (src dst : GPR) (imm : BitVec 12) (pointer : Address)
    (known : src.has s pointer) (srcReg : src.reg ≠ .nextPC) (dstReg : dst.reg ≠ .nextPC)
    (site : off ∈ im.code.starts) (row : im.atInstruction off = some (width, .LOAD (imm,src.number,dst.number,false,8)))
    (grant : MayRead g (pointer+sign_extend imm)) :
    Fragment l g s [event (addr (im.base l) off) width (some (pointer+sign_extend imm,8))] []
      (afterRegister dst s (addr (im.base l) off) width (liveWord g s (pointer+sign_extend imm))) := by
  have dec := decodeSite loaded head.frame im off site head.pc row
  exact (retireStep dec.atPC rfl dec.inside dec.running dec.fetched
    (observeLoad dec.atPC (src.reads _ _ known))
    (loadEffect loaded (stageFrame head.frame _ _) imm (src.stageRead known srcReg) grant (dst.writes _ _))
    (nextAfterRegister dstReg)).fragment

theorem storeAt {l : Load .linuxRV} {g : Guest} {im : Image} {s : RAMMachine} {off width : Nat}
    (loaded : Loaded l g) (head : AtSite l g im off s)
    (base src : GPR) (imm : BitVec 12) (pointer value : Address)
    (address : base.has s pointer) (data : src.has s value)
    (baseReg : base.reg ≠ .nextPC) (srcReg : src.reg ≠ .nextPC)
    (site : off ∈ im.code.starts) (row : im.atInstruction off = some (width, .STORE (imm,src.number,base.number,8)))
    (grant : MayWrite g (pointer+sign_extend imm)) :
    Fragment l g s [event (addr (im.base l) off) width none (some (pointer+sign_extend imm,8))] []
      (afterStore g s (addr (im.base l) off) width (pointer+sign_extend imm) value) := by
  have dec := decodeSite loaded head.frame im off site head.pc row
  exact (retireStep dec.atPC rfl dec.inside dec.running dec.fetched
    (observeStore dec.atPC (base.reads _ _ address))
    (storeEffect loaded (stageFrame head.frame _ _) imm (base.stageRead address baseReg)
      (src.stageRead data srcReg) grant) (read_put _ _ _)).fragment

theorem afterRegisterKnown (r : GPR) (s : RAMMachine) (pc : Address) (width : Nat) (v : Address)
    (notPC : r.reg ≠ .PC) : r.has (afterRegister r s pc width v) v := by
  unfold GPR.has afterRegister
  rw [read_put_other _ _ _ _ notPC]
  exact r.atSet _ _

theorem afterRegisterOther (r q : GPR) (s : RAMMachine) (pc : Address) (width : Nat) (v a : Address)
    (notPC : q.reg ≠ .PC) (notNext : q.reg ≠ .nextPC) (different : q.reg ≠ r.reg) (known : q.has s a) :
    q.has (afterRegister r s pc width v) a := by
  unfold GPR.has afterRegister
  rw [read_put_other _ _ _ _ notPC]
  exact q.stageKnown known notNext |> r.otherSet q _ _ _ different

theorem afterStoreKnown (g : Guest) (s : RAMMachine) (r : GPR) (pc : Address) (width : Nat)
    (pointer value saved : Address) (notPC : r.reg ≠ .PC) (notNext : r.reg ≠ .nextPC) (known : r.has s saved) :
    r.has (afterStore g s pc width pointer value) saved := by
  unfold GPR.has afterStore
  rw [read_put_other _ _ _ _ notPC]
  change r.has (stage s pc width) saved
  exact r.stageKnown known notNext

theorem afterRegisterBytes (r : GPR) (g : Guest) (s : RAMMachine) (pc : Address) (width : Nat) (value : Address) :
    bytesAt g (afterRegister r s pc width value) = bytesAt g s := rfl

theorem afterStoreBytes {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g)
    (s : RAMMachine) (pc : Address) (width : Nat) {pointer : Address} (grant : MayWrite g pointer)
    (fit : pointer.toNat + 8 ≤ 2^64) (value : Address) (x : Nat) (valid : x < 2^64) :
    bytesAt g (afterStore g s pc width pointer value) x =
      wordStore (bytesAt g s) pointer.toNat value.toNat x :=
  patchBytes loaded (stage s pc width) grant fit value x valid

theorem storeZeroAt {l : Load .linuxRV} {g : Guest} {im : Image} {s : RAMMachine} {off width : Nat}
    (loaded : Loaded l g) (head : AtSite l g im off s)
    (base : GPR) (imm : BitVec 12) (pointer : Address)
    (address : base.has s pointer) (baseReg : base.reg ≠ .nextPC)
    (site : off ∈ im.code.starts) (row : im.atInstruction off = some (width, .STORE (imm,.Regidx 0,base.number,8)))
    (grant : MayWrite g (pointer+sign_extend imm)) :
    Fragment l g s [event (addr (im.base l) off) width none (some (pointer+sign_extend imm,8))] []
      (afterStore g s (addr (im.base l) off) width (pointer+sign_extend imm) 0) := by
  have dec := decodeSite loaded head.frame im off site head.pc row
  exact (retireStep dec.atPC rfl dec.inside dec.running dec.fetched
    (observeStore dec.atPC (base.reads _ _ address))
    (storeEffect loaded (stageFrame head.frame _ _) imm (base.stageRead address baseReg)
      (zeroRead _) grant) (read_put _ _ _)).fragment

theorem shiftFourAt {l : Load .linuxRV} {g : Guest} {im : Image} {s : RAMMachine} {off width : Nat}
    (loaded : Loaded l g) (head : AtSite l g im off s)
    (src dst : GPR) (value : Address) (known : src.has s value)
    (srcReg : src.reg ≠ .nextPC) (dstReg : dst.reg ≠ .nextPC)
    (site : off ∈ im.code.starts)
    (row : im.atInstruction off = some (width, .SHIFTIOP (4,src.number,dst.number,.SLLI))) :
    Fragment l g s [event (addr (im.base l) off) width] []
      (afterRegister dst s (addr (im.base l) off) width (value <<< (4 : Nat))) := by
  apply Step.fragment (runRegister (decodeSite loaded head.frame im off site head.pc row) dst _ dstReg True.intro ?_)
  exact shiftEffect 4 (src.stageRead known srcReg) (dst.writes _ _)

end Quic.RecvPN.RISCV64
