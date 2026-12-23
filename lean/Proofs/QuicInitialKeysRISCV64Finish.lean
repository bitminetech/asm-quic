import Proofs.QuicInitialKeysRISCV64Gate
noncomputable section
namespace Quic.InitialKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.InitialKeys.Registered
open Quic.HkdfExtract (atByte within)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HkdfExtract (plus)

theorem Issued.preserve (h : Issued p base s t) (e : Entry p base s perm)
    (post : Quic.InitialDerive.Post (bottom s) 2048 (pointers base s) (count p s)
      (view p t).byteAt (view p u).byteAt) :
    Slots p s u := by
  intro j hj
  refine Eq.trans ?_ (h.held.slots j hj)
  apply mapped_agrees
  intro k hk
  let a := atByte (slot s j) k
  have addr : a = atByte (bottom s) (2048 + 8 * j + k) := by
    rw [← plus,← plus,stackAt];rfl
  have pos : a.toNat = (bottom s).toNat + (2048 + 8 * j + k) := by
    rw [addr,(total e).index (by omega)]
  apply post.frame a
  · unfold within;omega
  · rw [Quic.InitialDerive.size]
    exact fun hit => e.buffers.output.apart a hit (by unfold within;omega)

def exitLog (base : Address) (s : RAMMachine) :=
  [quiet base 52] ++ restoreLog base (stack s)

theorem finish (e : Entry p base s perm) (ok : count p s ≤ 20)
    (path : Path base s (launchLog base s) t) (h : Issued p base s t)
    (child : Quic.InitialDerive.RISCV64.Entry p (childPC base) t perm ∧ Quic.InitialDerive.RISCV64.Grants p (childPC base) t perm)
    {log} (run : Quic.InitialDerive.RISCV64.RunTo p (childPC base) t u perm log) :
    Run p base s perm (.accept (launchLog base s) log (exitLog base s)) := by
  have steps := run
  obtain ⟨_,_,_,_,_,_,_,_,pc,sp,_,_,frame,post⟩ := steps
  rw [h.low,h.args,h.length e] at post
  have pos : At p base s u 52 := ⟨pc.trans (congrArg some h.retEq),
    frame_trans h.frame (frame_weaken frame (fun _ => h.scope _))⟩
  obtain ⟨p52,g⟩ := pos.addi e (zero _) (.inl rfl) 10 (valid 10 (by decide)) 0 site52
  have ptr : HasWord u 2 (stack s) := sp.trans h.held.sp
  obtain ⟨out,exit,ret,sp',regs,res,mem,last⟩ :=
    restorePath (result:=0) e ⟨g,carried g ptr (by decide),written g (by decide),h.preserve e post⟩
  refine ⟨out,⟨ok,t,u,path,rfl,child,run,p52.trans exit,rfl⟩,ret,sp',regs,last,0,res,?_⟩
  rw [unchanged (p:=p) (show out.mem = u.mem from mem)]
  exact accepted (depth:=2048) e.buffers (by decide) ok (h.same e) post

#print axioms finish
end Quic.InitialKeys.RISCV64
