import Expected.QuicHpCoreRISCV64Outcome
import Proofs.QuicHpCoreRISCV64Commit

noncomputable section
namespace Quic.HpCore.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.HpCore.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}
open Quic.HpMask (zeroInput)
open Crypto.HMACSHA256 (EncodedByteList)

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Native (Match)
attribute [local irreducible] Arm64.Memory.read64


theorem protectedByte (e : Entry p base s perm) (frame : Frame s u (writes p s))
    (m : ¬ within (bottom s) 1696 a) (n : ¬ within (mask s) 16 a) :
    (view p u).byteAt a = (view p s).byteAt a := by
  apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
  apply frame.2
  intro hit
  have outside (b : Addr) (k : Nat) (endOk : b.toNat + k ≤ 2^64) (away : ¬ within b k a)
      (owned : owns p b k (p.physical a).toNat) : False := by
    obtain ⟨j,hj,eq⟩ := owned
    have loc := e.unique a (b + BitVec.ofNat 64 j) hit (BitVec.toNat_inj.mp eq.symm)
    apply away
    rw [loc]
    unfold within
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  exact hit.elim (outside _ _ (total e).fits m) (outside _ _ e.buffers.mask.bound n)


def transcript (base : Address) (s : RAMMachine) (aes : List (List Access)) : Trace :=
  ⟨launchLog base s,aes,finishLog base s ++ restoreLog base (stack s)⟩

theorem sameTrace (base : Address) (same : Public s t) {xs ys} (inner : xs = ys) :
    transcript base s xs = transcript base t ys := by
  simp only [transcript,launchLog,counterLog,headerLog,finishLog,slot,stack,inner,same.1,same.2.2.1,same.2.2.2.1]

theorem budget {c : WrapperInvocation base} (z : c.input = zeroInput) : c.bound ≤ aesLimit := by
  rw [WrapperInvocation.bound,z]
  decide +kernel

theorem complete (e : Entry p base s perm) (pre : Path base s (launchLog base s) t)
    {c : WrapperInvocation (childPC base)} (z : c.input = zeroInput)
    (run : Linux.Run t (wrapperEvents c) u) (len : (wrapperEvents c).length ≤ c.bound)
    (back : Returned p base s u) (rights : ∀ group ∈ wrapperEvents c, ∀ a ∈ group,
      Native.GrantAt (scope p base s t perm) a) :
    Run p base s perm (transcript base s (wrapperEvents c)) := by
  obtain ⟨v,store,h,bytes⟩ := commit e back
  obtain ⟨out,restore,pc,sp,nv,rv,mem,frame⟩ := restorePath e h
  refine ⟨out,⟨t,u,pre,rfl,run,Nat.le_trans len (budget z),rights,store.trans restore,rfl⟩,
    pc,sp,nv,rv,frame,?_,fun _ => protectedByte e frame⟩
  unfold view
  rw [mem]
  exact bytes

theorem equal (p : Placement) (base : Address) : EqualAt p base := by
  intro s t l r es et pub
  obtain ⟨e,g⟩ := es
  obtain ⟨f,k⟩ := et
  obtain ⟨a,pa,h⟩ := launch e
  obtain ⟨b,pb,j⟩ := launch f
  obtain ⟨ca,u,ea,za,runA,lenA,postA,rightsA⟩ := h.invoke e g
  obtain ⟨cb,v,eb,zb,runB,lenB,postB,rightsB⟩ := j.invoke f k
  have same := wrapper_trace_public ca cb (by rw [ea,eb];exact h.args.public j.args rfl pub)
  have left := complete e pa za runA lenA postA rightsA
  rw [sameTrace base pub same] at left
  exact ⟨_,left,complete f pb zb runB lenB postB rightsB⟩

#print axioms equal

end Quic.HpCore.RISCV64
