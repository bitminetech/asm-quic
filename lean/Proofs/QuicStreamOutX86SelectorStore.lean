import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86Selected

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}

open Quic.StreamAdvance.X86_64 (bytes_address)

theorem selectorWrite (g : Geometry os.profile a.b) :
    writes os.profile a.b (cell os.profile a.b 80) 4 :=
  .inr (.inr (.inr (.inr (g.frameWord (off := 80) (by cases os <;> decide) (by decide)))))

theorem writeSelector (e : Loaded l a) (h : Selected a m q job sel s) :
    let t := inst1163 s
    let tag := t.mem.readSize .q (cell os.profile a.b 80)
    Framed a t ∧ Installed os.profile a.b m (bytes t.mem) (stagedSlots a tag) ∧
    tag.setWidth 32 = sel.word.setWidth 32 := by
  intro t tag
  have g := e.geometry
  let v := cell os.profile a.b 80
  have store : t.mem = s.mem.writeSize .d v (sel.word &&& 4294967295) := by
    dsimp only [t,inst1163]
    rw [h.active.sp,h.tag];rfl
  have span : inside (a.b.scratch os.profile) v 8 :=
    g.frameWord (off := 80) (by cases os <;> decide) (by decide)
  have pos : v.toNat = (a.b.fp os.profile).toNat + 80 :=
    Quic.HeapAlloc.Registered.offset_nat g.frameValid (d := 80) (w := 8) (by change 80+8 ≤ frame os.profile;cases os <;> decide) (by decide)
  have unchanged (x : Address) (miss : ¬ (Region.mk v 8).Contains x) :
      bytes t.mem x.toNat = bytes s.mem x.toNat := by
    refine (bytes_address t.mem x).trans ((congrArg UInt8.ofBitVec ?_).trans (bytes_address s.mem x).symm)
    rw [store]
    apply Quic.HeapAlloc.X86_64.writeN_other
    intro i hi eq
    change i < 4 at hi
    apply miss
    rw [eq]
    exact offset_in (subvalid g.scratch span) (includes (Nat.le_refl 8)) (by omega)
  have old := h.bank
  refine ⟨h.active.frame.extend ?_,⟨?_,?_,?_⟩,?_⟩
  · rw [store]
    exact fun x no => Quic.HeapAlloc.X86_64.writeN_other _ _ _ _ 4
      (fun i hi eq => no (eq ▸ g.writeByte (selectorWrite g) hi))
  · exact fun x no => (unchanged x (fun hit => no (submem span hit))).trans (old.outside x no)
  · intro d w hit
    rcases List.mem_cons.mp hit with eq|mem
    · cases eq
      exact (Quic.TPWrite.X86_64.read_word _ _ (subvalid g.scratch span)).symm
    have sep : 88 ≤ d := by
      simp [dataSlots,controlSlots,saved] at mem
      omega
    obtain ⟨area,loc,_⟩ := old.aligned _ _ mem
    refine (sameWord (subvalid g.scratch area) (includes (Nat.le_refl 8)) ?_).trans
      (old.value _ _ mem)
    intro x live
    apply unchanged
    simp only [Region.Contains] at live ⊢
    omega
  · intro d w hit
    rcases List.mem_cons.mp hit with eq|mem
    · cases eq
      exact ⟨span,pos,by change v.toNat%8 = 0;have := g.fp_aligned;omega⟩
    exact old.aligned _ _ mem
  · unfold tag
    rw [store]
    exact selectorStore s.mem v sel

end Quic.StreamOut.X86_64
