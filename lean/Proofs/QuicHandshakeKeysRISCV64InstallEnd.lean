import Proofs.QuicHandshakeKeysRISCV64InstallCall
noncomputable section
namespace Quic.HandshakeKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HandshakeKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


variable {x y : RAMMachine} {rights : Native.Rights}

def AfterInstall (p : Placement) (base : Address) (s t u : RAMMachine) :=
  Resident p base s u ∧ At p base s u 106 ∧
    Quic.InstallKeys.Post (stack s-1744) 1744 (pair (pointers base s)) (view p t).byteAt (view p u).byteAt

theorem ReadyInstall.finish (r : ReadyInstall p base s t) (e : Entry p base s perm) {log}
    (run : Quic.InstallKeys.RISCV64.RunTo p (installPC base) t u perm log) (init : Native.Initialized u) :
    AfterInstall p base s t u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,pc,sp,regs,ret,post,frame⟩ := run
  have recent : Frame t u (extra p s) := frame_weaken frame (fun _ => r.writes)
  have pos : At p base s u 106 :=
    ⟨pc.trans (congrArg some r.linkEq),frame_trans r.frame (frame_weaken recent (fun _ w => .inr w))⟩
  rw [Quic.InstallKeys.RISCV64.bottom,r.spEq,r.args] at post
  refine ⟨r.resume e sp regs init recent ?_,pos,post⟩
  intro a f w
  have far := fun x => f (smaller e (n:=1744) (by decide) a x)
  exact post.frame a far (fun h => w (.inl (.inr h)))

theorem installPair (e : Entry p base s perm) (f : Entry p base x rights)
    (g : Grants p base s perm) (j : Grants p base x rights) (pub : Public p s x)
    (r : ReadyInstall p base s t) (q : ReadyInstall p base x y) :
    ∃ log u v, Install p base t u perm log ∧ Install p base y v rights log ∧
      AfterInstall p base s t u ∧ AfterInstall p base x y v := by
  have l := r.entry e g
  have m := q.entry f j
  obtain ⟨log,⟨u,w,wi⟩,⟨v,z,zi⟩⟩ := Quic.InstallKeys.RISCV64.equalSustained
    (installPC base) p t y perm rights l m (r.visible q e f pub)
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e w wi,q.finish f z zi⟩

end Quic.HandshakeKeys.RISCV64
