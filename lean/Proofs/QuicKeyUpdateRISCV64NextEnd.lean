import Proofs.QuicKeyUpdateRISCV64NextCall
noncomputable section
namespace Quic.KeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.KeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


variable {x y : RAMMachine} {rights : Native.Rights}

def AfterNext (p : Placement) (base : Address) (s t u : RAMMachine) :=
  At p base s u 374 ∧ HasWord u 2 (stack s) ∧ HasWord u 9 (conn s) ∧ Slots p s u 13 ∧ HasWord u 10 (conn s+1944) ∧
    Quic.NextRxKeys.Post (stack s-1824) 1824 (nextArgs (pointers base s)) (view p t).byteAt (view p u).byteAt

theorem ReadyNext.finish (r : ReadyNext p base s t) (e : Entry p base s perm) {log}
    (run : Quic.NextRxKeys.RISCV64.RunTo p (nextPC base) t u perm log) :
    AfterNext p base s t u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,pc,sp,regs,ret,post,frame⟩ := run
  have recent : Frame t u (extra p s) := frame_weaken frame (fun _ => r.writes e)
  have pos : At p base s u 374 :=
    ⟨pc.trans (congrArg some r.linkEq),frame_trans r.frame (frame_weaken recent (fun _ w => .inr w))⟩
  rw [Quic.NextRxKeys.RISCV64.bottom,r.spEq,r.args] at post
  refine ⟨pos,sp.trans r.sp,(regs 2 (by decide)).trans r.owner,r.keepSlots e recent,?_,post⟩
  have dst : Quic.NextRxKeys.RISCV64.dstAt t = conn s+1896 :=
    congrArg (· + 1896) r.connEq
  rw [dst,BitVec.add_assoc] at ret
  exact ret

theorem nextPair (e : Entry p base s perm) (f : Entry p base x rights)
    (g : Grants p base s perm) (j : Grants p base x rights) (pub : Public p s x)
    (r : ReadyNext p base s t) (q : ReadyNext p base x y) :
    ∃ log u v, Next p base t u perm log ∧ Next p base y v rights log ∧
      AfterNext p base s t u ∧ AfterNext p base x y v := by
  have l := r.entry e g
  have m := q.entry f j
  obtain ⟨log,⟨u,w⟩,⟨v,z⟩⟩ := Quic.NextRxKeys.RISCV64.equalSustained
    (nextPC base) p t y perm rights l m (r.visible q e f pub)
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e w,q.finish f z⟩

end Quic.KeyUpdate.RISCV64
