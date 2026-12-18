import Expected.QuicCertExtsX86Machine
import Proofs.QuicCertExtsX86Children
import Proofs.QuicCertExtsGrants

namespace Quic.CertExts.X86_64
open X86
open Quic.Baseline
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Load Profile)
open Quic.CertExts.Registered

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s : Cpu} {i : Nat} {j : Site} {bs : List UInt8}

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

structure PolicyStaged (a : Invocation os) (s : Cpu) (bs : List UInt8) : Prop where
  pc : s.rip = a.b.policyEntry
  stack : s.regs.rsp = a.b.childSP os.profile
  link : s.mem.readSize .q s.regs.rsp = a.b.policyResume os.profile
  live : s.ms = none
  base : s.regs.rdi = a.b.slot os.profile 64
  count : s.regs.rsi = a.b.slot os.profile 72
  dest : s.regs.rdx = a.b.slot os.profile 80
  extent : (s.mem.readSize .q (a.b.slot os.profile 72)).toNat = bs.length
  content : ExtUnderstood.slice s.mem.read (a.b.slot os.profile 64) bs.length = bs
  text : Text a s.mem


theorem policyEntry (e : Loaded l a) (len : bs.length = 3) (h : PolicyStaged a s bs) :
    Quic.ExtUnderstood.X86_64.key (os := policyOS os) (policyLoad os a.callee.policy) s = policyKey os.profile a.b bs ∧
    Quic.ExtUnderstood.X86_64.Loaded (policyOS os) (policyLoad os a.callee.policy) s := by
  have r := e.link
  have g := e.geometry
  have entry : (policyLoad os a.callee.policy).actualEntry = a.b.policyEntry := by
    cases os <;> exact r.policyEntry.symm
  have ret : ExtUnderstood.callReturn (policyLoad os a.callee.policy) = a.b.policyResume os.profile := by
    cases os <;> exact r.policyReturn
  have key : Quic.ExtUnderstood.X86_64.key (os := policyOS os) (policyLoad os a.callee.policy) s =
      policyKey os.profile a.b bs := by
    unfold Quic.ExtUnderstood.X86_64.key policyKey Quic.ExtUnderstood.X86_64.extent
    rw [entry,ret,h.base,h.count,h.dest,h.stack,h.extent,h.content]
  refine ⟨key,?_,?_,h.pc.trans entry.symm,h.live,?_,?_,?_,?_,?_,?_⟩
  · cases os <;> exact r.policyIdentity
  · rw [key]
    cases os <;> exact g.policyCall bs len
  · rw [entry]; exact h.text.policy

  · rw [h.stack]; cases os <;> exact g.facts.aligned
  · rw [ret]; exact h.link
  · rw [ret]; exact (e.executable _ ⟨a.b.code os.profile,List.mem_cons_self,g.policyMember⟩).2
  · rw [entry]
    intro k mem
    have bound : k < 63 := by
      exact (show ∀ n ∈ Quic.ExtUnderstood.X86_64.offsets, n < 63 by decide +kernel) k mem
    have fit : k < (a.b.policy os.profile).size := by cases os <;> exact bound
    have pos := HeapAlloc.Registered.offset_nat g.policyValid (d := k) (w := 1) fit (by decide)
    refine (e.executable _ ⟨a.b.policy os.profile,by simp [Buffers.images],?_⟩).2
    change (a.b.policy os.profile).Contains ((a.b.policy os.profile).base + BitVec.ofNat 64 k)
    unfold Region.Contains
    rw [pos]
    omega
  · rw [ret,entry]; cases os <;> exact g.policyOutside

end Quic.CertExts.X86_64
