import Proofs.QuicExpandLabelRISCV64Equal
import Proofs.QuicDeriveSecretRISCV64Grants

noncomputable section
namespace Quic.DeriveSecret.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.DeriveSecret.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

structure Written (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pos : At p base s t 66
  sp : HasWord t 2 (stack s)
  slots : Slots p s t 13
  result : HasWord t 10 ((pointers s).dst+32)
  effect : Post (bottom s) 1632 (pointers s) (count p s) (view p s).byteAt (view p t).byteAt

theorem Ready.endCall (r : Ready p base s t u) (e : Entry p base s perm)
    (h : Resumed p base s t) {v : RAMMachine} {log}
    (done : Quic.ExpandLabel.RISCV64.RunTo p (expandPC base) u v perm log) :
    Written p base s v := by
  obtain ⟨x,y,_,_,_,_,⟨pc,sp,_,ret,frame,post⟩,_⟩ := done
  rw [r.writes] at frame
  rw [r.low,r.args] at post
  rw [r.args] at ret
  refine ⟨⟨pc.trans (congrArg some r.linkEq),frame_trans r.frame
    (frame_weaken frame (fun _ w => .inr (.inr w)))⟩,sp.trans r.sp,?_,ret,
    commit e.inputs ?_ (by decide) post⟩
  · intro i hi
    refine Eq.trans ?_ (h.slots i hi)
    apply mapped_agrees
    intro j hj
    rw [slot,addOffset]
    refine (unchanged frame p _ (e.expandSep _ (by omega))).trans ?_
    unfold view
    rw [r.mem]
  · unfold view
    rw [r.mem]
    exact h.effect

theorem pair (p : Placement) (base : Address) (s t : RAMMachine) (l r : Native.Rights)
    (e : Quic.ExpandLabel.RISCV64.Entry p base s l)
    (f : Quic.ExpandLabel.RISCV64.Entry p base t r) (pub : Quic.ExpandLabel.RISCV64.Public p s t) :
    ∃ trace a b, Quic.ExpandLabel.RISCV64.RunTo p base s a l trace ∧
      Quic.ExpandLabel.RISCV64.RunTo p base t b r trace := by
  obtain ⟨trace,⟨x,y,a,h⟩,⟨q,w,b,g⟩⟩ := Quic.ExpandLabel.RISCV64.equal p base s t l r e f pub
  exact ⟨trace,a,b,⟨x,y,h⟩,⟨q,w,g⟩⟩

end Quic.DeriveSecret.RISCV64
