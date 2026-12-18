import Proofs.QuicDerNextARM64Aligned
import Proofs.QuicExtUnderstoodARM64
import Proofs.QuicCertExtsBinding
import Expected.QuicCertExtsARM64Children

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.CertExts.Registered

def derTrace (os : OS) (k : DerNext.Public) : List DerNext.Access :=
  DerNext.alignedHead os.profile k ++
    Quic.DerNext.ARM64.trace (DerNext.suffixKey os.profile k)

theorem derLength (os : OS) (k : DerNext.Public) : (derTrace os k).length ≤ 46 := by
  unfold derTrace Quic.DerNext.ARM64.trace
  rw [List.length_append,DerNext.alignedHead,List.length_map,List.length_map]
  generalize DerNext.route _ = row
  cases os <;> cases row <;> first | decide | rename_i flag; cases flag <;> decide

theorem policyLength (k : ExtUnderstood.Public) : (Quic.ExtUnderstood.ARM64.trace k).length ≤ 40 := by
  unfold Quic.ExtUnderstood.ARM64.trace
  rw [List.length_map]
  cases ExtUnderstood.route k.bytes <;> decide

theorem applyDer {os : OS} {l : Load os.profile} {d : Calls os.profile} {b : Buffers}
    (r : Resolved l d b) (j : Site) (s : State) (atEntry : s.pc = b.derEntry)
    (resume : s.readReg64 .lr = DerNext.callReturn (d.der j))
    (loaded : Quic.DerNext.ARM64.AlignedLoaded os (d.der j) s) (k : DerNext.Public)
    (keyEq : Quic.DerNext.ARM64.alignedKey (os := os) (d.der j) s = k) :
    ∃ t, Route engine os.profile b (children os d) [.der (derTrace os k)] s t ∧
      t.pc = DerNext.callReturn (d.der j) ∧ Quic.DerNext.ARM64.input t = (DerNext.results k).1 ∧
      t.status = .Running ∧ Quic.DerNext.ARM64.AlignedFrame s t ∧
      t.mem = Quic.DerNext.ARM64.specMemory k s.mem := by
  subst k
  obtain ⟨t,run,post⟩ := Quic.DerNext.ARM64.alignedExec os (d.der j) s loaded
  refine ⟨t,.call .der (congrArg some atEntry) ⟨j,_,resume,run⟩
    ⟨j,_,rfl,loaded,run,?_⟩ ?_,post⟩
  · cases os
    · exact Quic.DerNext.ARM64.linux_aligned_equal
    · exact Quic.DerNext.ARM64.windows_aligned_equal
    · exact Quic.DerNext.ARM64.macos_aligned_equal
  · intro u other
    obtain ⟨i,es,pc,second⟩ := other
    have eq : i = j := Buffers.different os.profile b
      ((r.resume i).symm.trans ((pc.symm.trans resume).trans (r.resume j)))
    subst i
    exact Quic.DerNext.ARM64.alignedUnique loaded run second

theorem applyPolicy (os : OS) (d : Calls os.profile) (b : Buffers) (s : State)
    (atEntry : s.pc = b.policyEntry)
    (loaded : Quic.ExtUnderstood.ARM64.Loaded (policyOS os) (policyLoad os d.policy) s)
    (k : ExtUnderstood.Public)
    (keyEq : Quic.ExtUnderstood.ARM64.key (os := policyOS os) (policyLoad os d.policy) s = k) :
    ∃ t, Route engine os.profile b (children os d) [.policy (Quic.ExtUnderstood.ARM64.trace k)] s t ∧
      t.pc = ExtUnderstood.callReturn (policyLoad os d.policy) ∧
      Quic.ExtUnderstood.ARM64.input t = 0 ∧ t.status = .Running ∧ Quic.ExtUnderstood.ARM64.Frame s t ∧
      t.mem = s.mem.write64 (Quic.ExtUnderstood.ARM64.output s) (ExtUnderstood.reference k.bytes).2 := by
  subst k
  obtain ⟨t,run,post⟩ := Quic.ExtUnderstood.ARM64.modelExec (policyOS os) (policyLoad os d.policy) s loaded
  refine ⟨t,.call .policy (congrArg some atEntry) ⟨_,run⟩
    ⟨_,rfl,loaded,run,?_⟩ ?_,run.2.1,post⟩
  · cases os
    · exact Quic.ExtUnderstood.ARM64.linux_equal
    · exact Quic.ExtUnderstood.ARM64.windows_equal
    · exact Quic.ExtUnderstood.ARM64.macos_equal
  · intro u other
    obtain ⟨es,second⟩ := other
    exact (Quic.ExtUnderstood.ARM64.uniqueReturn run.1 second.1 run.2.1 second.2.1 run.2.2 second.2.2).1

end Quic.CertExts.ARM64
