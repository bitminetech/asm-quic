import Proofs.QuicOnFinRISCV64Repair

noncomputable section
namespace Quic.OnFin.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within plus inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HeapFree.RISCV64 (Condition branch_effect)
open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)
variable {dest : Nat} {d : Address}


structure Resume (p : Placement) (base : Address) (s u : RAMMachine) : Prop where
  pos : At p base s u 66
  slots : Slots p s u
  sp : HasWord u 2 (stack s)
  arg : HasWord u 19 (wire s)
  tlsPtr : HasWord u 18 (tls s)
  word0 : HasWord u 20 (rd p s (part s 0))
  word1 : HasWord u 21 (rd p s (part s 8))
  word2 : HasWord u 22 (rd p s (part s 16))
  word3 : HasWord u 23 (rd p s (part s 24))
  post : Produced (bottom s) 2112 (pointers base s) (count p s) (view p s).byteAt (view p u).byteAt (slot s 14)

theorem resume (e : Entry p base s perm) (r : Ready p base s t)
    (exit : Quic.FinishedMac.RISCV64.Exit p (macPC base) t u) : Resume p base s u := by
  obtain ⟨pc,sp,regs,_,frame,out⟩ := exit
  rw [r.low,r.args,r.length e] at out
  refine ⟨⟨pc.trans (congrArg some r.linkEq),frame_trans r.frame (frame_weaken frame r.subset)⟩,
    ?_,sp.trans r.sp,(regs 4 (by decide)).trans r.arg,(regs 3 (by decide)).trans r.tlsPtr,
    (regs 5 (by decide)).trans r.word0,
    (regs 6 (by decide)).trans r.word1,
    (regs 7 (by decide)).trans r.word2,
    (regs 8 (by decide)).trans r.word3,
    produced e.buffers e.length (by decide) (outputIn e) r.data out⟩
  intro i hi
  refine Eq.trans ?_ (r.slots i hi)
  apply mapped_agrees
  intro j hj
  have loc := spillInside e hi hj
  apply out.frame
  · change ¬within (bottom s) 1920 (offset (slot s i) j)
    rw [slot,offsetPlus,within,offset,offset_nat _ _ (by
      have := (floor e).fits;omega),stackNat e,bottomNat e]
    have := e.lower;omega
  · exact fun hit => e.buffers.tls.apart _ (e.buffers.digest hit) loc
  · change ¬within (slot s 14) 32 (offset (slot s i) j)
    have loc' : (slot s 14).toNat = (stack s).toNat + 112 := (floor e).index (by decide : 112 < 192)
    rw [within,loc',slot,offsetPlus,offset,offset_nat _ _ (by have := (floor e).fits;omega)]
    omega

end Quic.OnFin.RISCV64
