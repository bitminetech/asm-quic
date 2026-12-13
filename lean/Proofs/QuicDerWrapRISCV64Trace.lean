import Proofs.QuicDerWrapRISCV64Output

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

noncomputable section
namespace Quic.DerWrap.RISCV64
open LeanRV64D Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

def trace (k : Public) : List Access :=
  prefixTrace k ++ headerSetupTrace k ++ publicationTrace k ++ copyTrace k k.count ++
  events k.entry [102,104]

def Scoped (k : Public) (e : Access) : Prop :=
  Safe .linuxRV image.length k e ∧ machine.ordinary k.entry e

private theorem siteBound (i : Nat) (isSite : i ∈ sites) :
    i < image.length ∧ 0 < (expandedAt i).get!.1 ∧ i + (expandedAt i).get!.1 ≤ image.length := by
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at isSite
  rcases isSite with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

private theorem scope (g : Geometry .linuxRV image.length k) (i : Nat) (member : i ∈ sites)
    (r wr : Option (Address × Nat))
    (read : ∀ a n, r = some (a,n) →
      Within (inputRegion k) a n ∨ Within (argsRegion k) a n ∨ Within (stackRegion .linuxRV k) a n)
    (write : ∀ a n, wr = some (a,n) → Within (outputRegion k) a n ∨ Within (writtenRegion k) a n) :
    Scoped k ⟨address k.entry i,(expandedAt i).get!.1,r,wr⟩ :=
  let b := siteBound i member
  ⟨⟨b.2.1, within_offset (g.validReads (codeRegion image.length k) (by simp [reads])) b.1 b.2.2,
      read,write⟩, ⟨i,member,rfl,rfl⟩⟩

private theorem plainScope (g : Geometry .linuxRV image.length k) (i : Nat) (member : i ∈ sites) :
    Scoped k (event k.entry i) :=
  scope g i member none none (fun _ _ h => by cases h) (fun _ _ h => by cases h)

private theorem readScope (g : Geometry .linuxRV image.length k) (i : Nat) (member : i ∈ sites)
    (permit : Within (inputRegion k) a n ∨ Within (argsRegion k) a n) :
    Scoped k (readAt k.entry i a n) :=
  scope g i member (some (a,n)) none
    (fun _ _ h => by cases h; exact permit.elim Or.inl (fun h => Or.inr (Or.inl h)))
    (fun _ _ h => by cases h)

private theorem writeScope (g : Geometry .linuxRV image.length k) (i : Nat) (member : i ∈ sites)
    (permit : Within (outputRegion k) a n ∨ Within (writtenRegion k) a n) :
    Scoped k (writeAt k.entry i a n) :=
  scope g i member none (some (a,n)) (fun _ _ h => by cases h)
    (fun _ _ h => by cases h; exact permit)

private theorem argumentScope (g : Geometry .linuxRV image.length k) (i w : Nat)
    (hi : i < 32) (hw : i + w ≤ 32) : Within (argsRegion k) (address k.args i) w :=
  within_offset (g.validReads _ (by simp [reads])) hi hw

private theorem outputScope (g : Geometry .linuxRV image.length k) (i : Nat) (hi : i < size k) :
    Within (outputRegion k) (address (output k) i) 1 :=
  within_offset (output_valid g) hi (by change i + 1 ≤ size k; omega)

private theorem copyScoped (g : Geometry .linuxRV image.length k) :
    ∀ e ∈ copyTrace k k.count, Scoped k e := by
  intro e he
  rw [copyTrace, List.mem_flatMap] at he
  obtain ⟨i, im, em⟩ := he
  have hi := List.mem_range.mp im
  simp only [copyStepTrace, events, List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    List.mem_cons,List.not_mem_nil,or_false] at em
  rcases em with rfl | rfl | rfl | rfl | rfl | rfl
  · exact readScope g 86 (by decide) (.inl (within_offset (input_valid g) hi (by change i + 1 ≤ k.count; omega)))
  · exact writeScope g 90 (by decide) (.inl (outputScope g _ (by unfold size; omega)))
  · exact plainScope g 94 (by decide)
  · exact plainScope g 96 (by decide)
  · exact plainScope g 98 (by decide)
  · exact plainScope g 100 (by decide)

private theorem prefixScoped (g : Geometry .linuxRV image.length k) :
    ∀ e ∈ prefixTrace k, Scoped k e := by
  intro e he
  simp only [prefixTrace,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact readScope g 0 (by decide) (.inr (argumentScope g 16 8 (by decide) (by decide)))
  · exact plainScope g 2 (by decide)
  · exact readScope g 4 (by decide) (.inr (argumentScope g 24 8 (by decide) (by decide)))
  · exact plainScope g 6 (by decide)
  · exact readScope g 8 (by decide) (.inr (argumentScope g 8 8 (by decide) (by decide)))
  · exact readScope g 10 (by decide) (.inr (by simpa only [addrZero] using argumentScope g 0 1 (by decide) (by decide)))
  · exact plainScope g 14 (by decide)

private theorem headerScoped (g : Geometry .linuxRV image.length k) :
    ∀ e ∈ headerSetupTrace k, Scoped k e := by
  have pos := headerSize_pos k.count
  have start : Scoped k (writeAt k.entry 16 (output k) 1) :=
    writeScope g 16 (by decide) (.inl (by simpa only [addrZero] using outputScope g 0 (by unfold size; omega)))
  intro e he
  by_cases sh : k.count < 128
  · simp only [headerSetupTrace,if_pos sh,events,List.map_cons,List.map_nil,List.append_nil,
      List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact start
    · exact plainScope g 20 (by decide)
    · exact plainScope g 22 (by decide)
    · exact plainScope g 26 (by decide)
  · by_cases md : k.count < 256
    · simp only [headerSetupTrace,if_neg sh,if_pos md,events,List.map_cons,List.map_nil,
        List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact start
      · exact plainScope g 20 (by decide)
      · exact plainScope g 22 (by decide)
      · exact plainScope g 26 (by decide)
      · exact plainScope g 30 (by decide)
      · exact plainScope g 34 (by decide)
      · exact plainScope g 58 (by decide)
      · exact writeScope g 62 (by decide) (.inl (outputScope g 1 (by unfold size headerSize; simp [sh,md] <;> omega)))
      · exact plainScope g 66 (by decide)
    · simp only [headerSetupTrace,if_neg sh,if_neg md,events,List.map_cons,List.map_nil,
        List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact start
      · exact plainScope g 20 (by decide)
      · exact plainScope g 22 (by decide)
      · exact plainScope g 26 (by decide)
      · exact plainScope g 30 (by decide)
      · exact plainScope g 34 (by decide)
      · exact plainScope g 38 (by decide)
      · exact writeScope g 42 (by decide) (.inl (outputScope g 1 (by unfold size headerSize; simp [sh,md] <;> omega)))
      · exact plainScope g 46 (by decide)
      · exact writeScope g 50 (by decide) (.inl (outputScope g 2 (by unfold size headerSize; simp [sh,md] <;> omega)))
      · exact plainScope g 54 (by decide)
      · exact plainScope g 56 (by decide)

theorem traceScope (g : Geometry .linuxRV image.length k) : ∀ e ∈ trace k, Scoped k e := by
  intro e he
  simp only [trace,List.mem_append,publicationTrace,events,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with ((((pr | hdr) | (rfl | rfl | rfl | rfl | rfl | rfl)) | body) | (rfl | rfl))
  · exact prefixScoped g e pr
  · exact headerScoped g e hdr
  · have pos := headerSize_pos k.count
    exact writeScope g 68 (by decide) (.inl (outputScope g _ (by unfold size; omega)))
  · exact plainScope g 72 (by decide)
  · exact plainScope g 74 (by decide)
  · exact plainScope g 78 (by decide)
  · exact writeScope g 80 (by decide) (.inr ⟨Nat.le_refl _,Nat.le_refl _⟩)
  · exact plainScope g 84 (by decide)
  · exact copyScoped g e body
  · exact plainScope g 102 (by decide)
  · exact plainScope g 104 (by decide)

private theorem copyLength (k : Public) (n : Nat) : (copyTrace k n).length = 6*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copyTrace, List.range_succ, List.flatMap_append, List.length_append]
    change (copyTrace k n).length + 6 = _
    rw [ih]
    omega

theorem traceBound (k : Public) : (trace k).length ≤ workBound .linuxRV k.count := by
  by_cases sh : k.count < 128 <;> by_cases md : k.count < 256 <;>
    simp [trace,prefixTrace,headerSetupTrace,publicationTrace,events,copyLength,workBound,sh,md] <;> omega

theorem beforeReturn (g : Geometry .linuxRV image.length k) : ∀ e ∈ trace k, e.pc ≠ k.resume := by
  intro e he eq
  obtain ⟨i,mem,pc,_⟩ := (traceScope g e he).2
  apply g.resumeOutside
  rw [← eq,pc]
  exact inside_offset (g.validReads (codeRegion image.length k) (by simp [reads])) (siteBound i mem).1

end Quic.DerWrap.RISCV64
