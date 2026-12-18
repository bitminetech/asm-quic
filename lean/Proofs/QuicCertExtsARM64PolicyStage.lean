import Expected.QuicCertExtsARM64Machine
import Proofs.QuicCertExtsARM64Children
import Proofs.QuicCertExtsGrants

namespace Quic.CertExts.ARM64
open Arm64
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load Profile)
open Quic.CertExts.Registered

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s : State} {i : Nat} {j : Site} {bs : List UInt8}

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

structure PolicyStaged (a : Invocation os) (s : State) (bs : List UInt8) : Prop where
  pc : s.pc = a.b.policyEntry
  stack : s.sp = a.b.childSP os.profile
  link : s.readReg64 .lr = a.b.policyResume os.profile
  live : s.status = .Running
  base : Quic.ExtUnderstood.ARM64.input s = a.b.slot os.profile 64
  count : Quic.ExtUnderstood.ARM64.count s = a.b.slot os.profile 72
  dest : Quic.ExtUnderstood.ARM64.output s = a.b.slot os.profile 80
  extent : (s.mem.read64 (a.b.slot os.profile 72)).toNat = bs.length
  content : ExtUnderstood.slice s.mem.read8 (a.b.slot os.profile 64) bs.length = bs
  text : Text a s.mem
  read : ∀ v n, inside (a.b.stack os.profile) v n → s.mem.canRead v n = true
  write : ∀ v n, inside (a.b.scratch os.profile) v n → s.mem.canWrite v n = true


theorem policyEntry (e : Loaded l a) (len : bs.length = 3) (h : PolicyStaged a s bs) :
    Quic.ExtUnderstood.ARM64.key (os := policyOS os) (policyLoad os a.callee.policy) s = policyKey os.profile a.b bs ∧
    Quic.ExtUnderstood.ARM64.Loaded (policyOS os) (policyLoad os a.callee.policy) s := by
  have r := e.link
  have g := e.geometry
  have entry : (policyLoad os a.callee.policy).actualEntry = a.b.policyEntry := by
    cases os <;> exact r.policyEntry.symm
  have ret : ExtUnderstood.callReturn (policyLoad os a.callee.policy) = a.b.policyResume os.profile := by
    cases os <;> exact r.policyReturn
  have key : Quic.ExtUnderstood.ARM64.key (os := policyOS os) (policyLoad os a.callee.policy) s =
      policyKey os.profile a.b bs := by
    unfold Quic.ExtUnderstood.ARM64.key policyKey
    rw [entry,ret,h.base,h.count,h.dest,h.stack,h.extent,h.content]
  refine ⟨key,?_,?_,h.pc.trans entry.symm,h.live,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · cases os <;> exact r.policyIdentity
  · rw [key]
    cases os <;> exact g.policyCall bs len
  · rw [entry]; exact h.text.policy

  · rw [h.count]; exact h.read _ _ (g.slotInside (by decide) (by decide)).2
  · rw [h.count,h.extent,len,h.base]
    exact fun k hk => h.read _ _ (g.oidRead hk)
  · rw [h.dest]; exact h.write _ _ (g.slotInside (by decide) (by decide)).1
  · rw [h.stack]; cases os <;> exact g.facts.aligned
  · rw [ret]; exact h.link
  · rw [ret]
    have pos : a.b.policyResume os.profile = a.b.entry + BitVec.ofNat 64 (4*173) := by cases os <;> rfl
    rw [pos]; exact (h.text.wrapper ⟨173,by decide +kernel⟩).1
  · rw [ret]
    have pos : a.b.policyResume os.profile = a.b.entry + BitVec.ofNat 64 (4*173) := by cases os <;> rfl
    rw [pos]; exact (h.text.wrapper ⟨173,by decide +kernel⟩).2.1
  · rw [ret,entry]; cases os <;> exact g.policyOutside

end Quic.CertExts.ARM64
