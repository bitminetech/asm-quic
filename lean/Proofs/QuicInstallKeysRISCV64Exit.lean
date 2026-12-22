import Proofs.QuicInstallKeysRISCV64Grants
noncomputable section
namespace Quic.InstallKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InstallKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine} {k : Direction} {done : List UInt8}


def more (p : Placement) (base : Address) (s : RAMMachine) :=
  next (pointers base s) (view p s).byteAt

theorem Ready.finish (r : Ready p base s t k done) (e : Entry p base s perm)
    (len : 272 + done.length = k.start) (init : Native.Initialized v) {log}
    (run : Quic.DeriveKeys.RISCV64.RunTo p (childPC base) t v perm log) :
    Returned p base s v k (more p base s done k) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pc,sp,regs,ret,post,frame⟩ := run
  have recent : Frame t v (extra p s) := frame_weaken frame (fun _ => r.writes)
  rw [r.low,r.params] at post
  rw [r.dst] at ret
  refine ⟨⟨sp.trans r.sp,(regs 4 (by decide)).trans r.space,(regs 6 (by decide)).trans r.tx,
    init,?_,r.progress.append e.inputs (by decide) k len post⟩,
    ⟨pc.trans (congrArg some r.linkEq),frame_trans r.frame
      (frame_weaken recent (fun _ w => .inr w))⟩,ret⟩
  intro i hi
  refine Eq.trans ?_ (r.slots i hi)
  apply mapped_agrees
  intro j hj
  rw [slot,addOffset]
  exact unchanged recent p _ (e.expandSep _ (by omega))

theorem pair {x y : RAMMachine} {other} {rights : Native.Rights}
    (e : Entry p base s perm) (f : Entry p base x rights)
    (g : Grants p base s perm) (j : Grants p base x rights) (pub : Public p s x)
    (r : Ready p base s t k done) (q : Ready p base x y k other)
    (a : 272 + done.length = k.start) (b : 272 + other.length = k.start) :
    ∃ log u v, Call p base t u perm log ∧ Call p base y v rights log ∧
      Returned p base s u k (more p base s done k) ∧ Returned p base x v k (more p base x other k) := by
  have l := r.entry e g a
  have m := q.entry f j b
  obtain ⟨log,⟨u,w,wi⟩,⟨v,z,zi⟩⟩ := Quic.DeriveKeys.RISCV64.equalSustained
    (childPC base) p t y perm rights l m (r.visible q pub)
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e a wi w,q.finish f b zi z⟩

end Quic.InstallKeys.RISCV64
