import Proofs.QuicShellUDPGeometry
import Expected.QuicShellReceivePlan
import Proofs.QuicHeapAllocRegion

namespace Quic.ShellUDP.Receive
open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.Put24.Contract (Profile)

variable {r : Routine} {a : Profile} {p : Key}

def Operand.check (r : Routine) (a : Profile) (p : Key) : Operand → Bool
  | .none => true
  | .frame _ d n => decide (d+n ≤ frameSize r a ∧ 0 < n)
  | .buffer rw d n => decide (d+n ≤ 176 ∧ 0 < n ∧
      rw = .read)
  | .part d n => decide (d+n ≤ p.extent ∧ 0 < n)
  | .store d n => decide (r = .receive ∧ d+n ≤ p.extent ∧ 0 < n)
  | .update => decide (r = .receive ∧ 24 ≤ p.extent)
  | .pushReturn | .popReturn => decide (a.stack = 8)

theorem cpuSafe (g : Geometry r a p) {off n d}
    (pos : 0 < n) (fit : off+n ≤ (image r a).code.length)
    (valid : Operand.check r a p d = true) :
    (cpu r a p off n d).safe r a p := by
  refine ⟨.inl (inside_offset g.code fit pos),?_⟩
  change ∀ op ∈ Operand.data r a p d, _
  cases d <;> simp only [Operand.check,decide_eq_true_eq] at valid
  · simp [Operand.data]
  · rename_i rw delta width
    simp only [Operand.data,List.forall_mem_singleton]
    cases rw <;> exact .inl (g.room delta width valid.1 valid.2)
  · rename_i rw delta width
    have h := inside_offset g.buffer (d := delta) (w := width) valid.1 valid.2.1
    simp only [Operand.data,List.forall_mem_singleton]
    cases rw
    · exact .inr (.inr (.inl h))
    · cases valid.2.2
  · rename_i delta width
    simp only [Operand.data,List.forall_mem_singleton]
    exact .inr (.inr (.inr (.inl (inside_offset g.part (d := delta) (w := width) valid.1 valid.2))))
  · rename_i delta width
    simp only [Operand.data,List.forall_mem_singleton]
    exact .inr ⟨valid.1,inside_offset g.part (d := delta) (w := width) valid.2.1 valid.2.2⟩
  · have fit : inside p.part (p.list+16) 8 :=
      inside_offset g.part (d := 16) (w := 8) valid.2 (by decide)
    simp only [Operand.data,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact ⟨.inr (.inr (.inr (.inl fit))),.inr ⟨valid.1,fit⟩⟩
  · simp only [Operand.data,List.forall_mem_singleton]
    exact .inl (g.callSlot valid)
  · simp only [Operand.data,List.forall_mem_singleton]
    exact .inr (.inl ⟨Nat.le_refl _,Nat.add_le_add_left (Nat.le_of_eq valid.symm) _⟩)

theorem trapSafe (g : Geometry r a p) {off n fd}
    (pos : 0 < n) (fit : off+n ≤ (image r a).code.length) :
    (trap p off n fd).safe r a p :=
  ⟨.inl (inside_offset g.code fit pos),by simp⟩

theorem bridgeSafe (g : Geometry r a p) {t off n load}
    (mem : t ∈ (image r a).imports) (pos : 0 < n) (fit : off+n ≤ t.code.length) :
    (bridge p t off n load).safe r a p := by
  refine ⟨.inr ⟨t,mem,inside_offset (g.imports t mem).1 fit pos⟩,?_⟩
  cases load
  · simp
  · simp only [if_true,List.forall_mem_singleton]
    exact .inr (.inr (.inr (.inr ⟨t,mem,Nat.le_refl _,Nat.le_refl _⟩)))

end Quic.ShellUDP.Receive
