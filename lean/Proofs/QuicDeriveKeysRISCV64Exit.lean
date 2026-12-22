import Proofs.QuicDeriveKeysRISCV64Bridge
import Proofs.QuicDeriveKeysRISCV64Grants
noncomputable section
namespace Quic.DeriveKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.DeriveKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine} {k : Part} {done : List UInt8}


def next (p : Placement) (base : Address) (s : RAMMachine) (done : List UInt8) (k : Part) :=
  done ++ derive (Quic.DeriveKeys.secret (pointers base s) (view p s).byteAt) k

theorem Ready.finish (r : Ready p base s t k done) (e : Entry p base s perm)
    (len : done.length = k.start) (init : Native.Initialized v) {log}
    (run : Quic.ExpandLabel.RISCV64.RunTo p (expandPC base) t v perm log) :
    Returned p base s v k (next p base s done k) := by
  obtain ⟨x,y,_,_,_,_,⟨pc,sp,regs,ret,frame,post⟩,_⟩ := run
  have recent : Frame t v (extra p s) := frame_weaken frame (fun _ => r.writes)
  rw [r.low,r.args] at post
  rw [r.args] at ret
  refine ⟨⟨sp.trans r.sp,(regs 2 (by decide)).trans r.src,(regs 3 (by decide)).trans r.dst,
    init,?_,r.progress.expand e.inputs e.labels (by decide) k len post⟩,
    ⟨pc.trans (congrArg some r.linkEq),frame_trans r.frame
      (frame_weaken recent (fun _ w => .inr w))⟩,?_⟩
  · intro i hi
    refine Eq.trans ?_ (r.slots i hi)
    apply mapped_agrees
    intro j hj
    rw [slot,addOffset]
    exact unchanged recent p _ (e.expandSep _ (by omega))
  · change v.regs.get? .x10 = some (atByte (atByte (dstPtr s) k.start) (BitVec.ofNat 64 k.length).toNat) at ret
    rw [show (BitVec.ofNat 64 k.length).toNat = k.length by cases k <;> decide] at ret
    exact ret

theorem pair {x y : RAMMachine} {other} {rights : Native.Rights}
    (e : Entry p base s perm) (f : Entry p base x rights)
    (g : Grants p base s perm) (j : Grants p base x rights) (pub : Public s x)
    (r : Ready p base s t k done) (q : Ready p base x y k other)
    (a : done.length = k.start) (b : other.length = k.start) :
    ∃ log u v, Call p base t u perm log ∧ Call p base y v rights log ∧
      Returned p base s u k (next p base s done k) ∧ Returned p base x v k (next p base x other k) := by
  have l := r.entry e g
  have m := q.entry f j
  obtain ⟨log,⟨u,w,wi⟩,⟨v,z,zi⟩⟩ := Quic.ExpandLabel.RISCV64.equalInitialized p
    (expandPC base) t y perm rights l m (r.visible q pub)
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e a wi w,q.finish f b zi z⟩

end Quic.DeriveKeys.RISCV64
