import Proofs.QuicDerNextX86_64Aligned
import Proofs.QuicExtUnderstoodX86_64
import Proofs.QuicCertExtsBinding
import Expected.QuicCertExtsX86Children

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.CertExts.Registered

def derTrace (os : OS) (k : DerNext.Public) : List DerNext.Access :=
  DerNext.alignedHead os.profile k ++
    Quic.DerNext.X86_64.trace (DerNext.suffixKey os.profile k)

theorem derLength (os : OS) (k : DerNext.Public) : (derTrace os k).length ≤ 46 := by
  unfold derTrace Quic.DerNext.X86_64.trace
  rw [List.length_append,DerNext.alignedHead,List.length_map,List.length_map]
  generalize DerNext.route _ = row
  cases os <;> cases row <;> first | decide | rename_i flag; cases flag <;> decide

theorem policyLength (k : ExtUnderstood.Public) : (Quic.ExtUnderstood.X86_64.trace k).length ≤ 40 := by
  unfold Quic.ExtUnderstood.X86_64.trace
  rw [List.length_map]
  cases ExtUnderstood.route k.bytes <;> decide

theorem applyDer {os : OS} {l : Load os.profile} {d : Calls os.profile} {b : Buffers}
    (r : Resolved l d b) (j : Site) (s : Cpu) (atEntry : s.rip = b.derEntry)
    (resume : s.mem.readSize .q s.regs.rsp = DerNext.callReturn (d.der j))
    (loaded : Quic.DerNext.X86_64.AlignedLoaded os (d.der j) s) (k : DerNext.Public)
    (keyEq : Quic.DerNext.X86_64.alignedKey (os := os) (d.der j) s = k) :
    ∃ t, Route engine os.profile b (children os d) [.der (derTrace os k)] s t ∧
      t.rip = DerNext.callReturn (d.der j) ∧ t.regs.rax = (DerNext.results k).1 ∧
      t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ Quic.DerNext.X86_64.AlignedFrame s t ∧
      t.mem = Quic.DerNext.X86_64.specMemory k s.mem := by
  subst k
  obtain ⟨t,run,post⟩ := Quic.DerNext.X86_64.alignedExec os (d.der j) s loaded
  refine ⟨t,.call .der (congrArg some atEntry) ⟨j,_,resume,run⟩
    ⟨j,_,rfl,loaded,run,?_⟩ ?_,post⟩
  · cases os
    · exact Quic.DerNext.X86_64.linux_aligned_equal
    · exact Quic.DerNext.X86_64.windows_aligned_equal
    · exact Quic.DerNext.X86_64.macos_aligned_equal
  · intro u other
    obtain ⟨i,es,pc,second⟩ := other
    have eq : i = j := Buffers.different os.profile b
      ((r.resume i).symm.trans ((pc.symm.trans resume).trans (r.resume j)))
    subst i
    exact Quic.DerNext.X86_64.alignedUnique loaded run second

theorem applyPolicy (os : OS) (d : Calls os.profile) (b : Buffers) (s : Cpu)
    (atEntry : s.rip = b.policyEntry)
    (loaded : Quic.ExtUnderstood.X86_64.Loaded (policyOS os) (policyLoad os d.policy) s)
    (k : ExtUnderstood.Public)
    (keyEq : Quic.ExtUnderstood.X86_64.key (os := policyOS os) (policyLoad os d.policy) s = k) :
    ∃ t, Route engine os.profile b (children os d) [.policy (Quic.ExtUnderstood.X86_64.trace k)] s t ∧
      t.rip = ExtUnderstood.callReturn (policyLoad os d.policy) ∧
      t.regs.rax = 0 ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8 ∧ Quic.ExtUnderstood.X86_64.Frame s t ∧
      t.mem = s.mem.writeSize .q s.regs.rdx (ExtUnderstood.reference k.bytes).2 := by
  subst k
  obtain ⟨t,run,post⟩ := Quic.ExtUnderstood.X86_64.modelExec (policyOS os) (policyLoad os d.policy) s loaded
  refine ⟨t,.call .policy (congrArg some atEntry) ⟨_,run⟩
    ⟨_,rfl,loaded,run,?_⟩ ?_,run.2.1,post⟩
  · cases os
    · exact Quic.ExtUnderstood.X86_64.linux_equal
    · exact Quic.ExtUnderstood.X86_64.windows_equal
    · exact Quic.ExtUnderstood.X86_64.macos_equal
  · intro u other
    obtain ⟨es,second⟩ := other
    exact (Quic.ExtUnderstood.X86_64.uniqueReturn run.1 second.1 run.2.1 second.2.1 run.2.2 second.2.2).1

end Quic.CertExts.X86_64
