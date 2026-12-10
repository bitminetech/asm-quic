import Proofs.QuicTlsHashX86_64Invoke
namespace Quic.TlsHash.X86_64
open X86
variable {link : LinkProfile}

private theorem separate_words {base : Val} {s : Cpu} (e : EntryConditions link base s)
    {i k : Nat} (first : i ≤ 12) (second : k ≤ 12) (distinct : i ≠ k) :
    ∀ j < 8, ∀ q < 8,
      spillAddress s i + BitVec.ofNat 64 j ≠ spillAddress s k + BitVec.ofNat 64 q := by
  intro j hj q hq same
  have eq := congrArg BitVec.toNat same
  rw [spill_byte_nat e first hj, spill_byte_nat e second hq] at eq
  have lower := e.stackLower
  omega

private theorem read_other_word {base : Val} {s : Cpu} (e : EntryConditions link base s) (m : Mem)
    (v : Val) {i k : Nat} (first : i ≤ 12) (second : k ≤ 12) (distinct : i ≠ k) :
    (m.writeSize .q (spillAddress s k) v).readSize .q (spillAddress s i) =
      m.readSize .q (spillAddress s i) := by
  apply read_word_unchanged
  intro j hj
  exact writeN_outside m _ _ v 8 (separate_words e first second distinct j hj)

theorem saved_word {base : Val} {s : Cpu} (e : EntryConditions link base s) (n : Nat) (room : n ≤ 6)
    {i : Nat} (used : i < n) :
    (spills s n).readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold spills
    by_cases newest : i = n
    · subst i
      exact read_write_word _ _ _
    · rw [read_other_word e _ _ (by omega) (by omega) (by omega)]
      exact ih (by omega) (by omega)

theorem returned_saved_word {base : Val} {s : Cpu} (e : EntryConditions link base s) {i : Nat} (used : i < 6) :
    (callMemory s).readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i) := by
  unfold callMemory
  rw [read_other_word e _ _ (by omega) (by decide) (by omega)]
  exact saved_word e 6 (by decide) used

theorem caller_return_slot {base : Val} {s : Cpu} (e : EntryConditions link base s) :
    (callMemory s).readSize .q s.regs.rsp = continuation s := by
  apply read_word_unchanged
  intro i hi
  apply call_memory_outside e
  have upper := e.stackUpper
  have lower := e.stackLower
  unfold outside
  rw [offset_nat _ _ (by omega)]
  omega

theorem post_frame_read {base : Val} {s t : Cpu} (e : EntryConditions link base s)
    (post : ShaReturn (entered link s) t) {a : Val}
    (digest : outside a (s.regs.rdi + 616).toNat 32)
    (stack : outside a (s.regs.rsp.toNat - 600) 504) :
    t.mem.read a = (callMemory s).read a := by
  have lower := e.stackLower
  have sp : (entered link s).regs.rsp.toNat = s.regs.rsp.toNat - 96 := spill_nat e (n := 12) (by decide)
  apply post.2.2.2.2.2.2 a digest
  rw [sp, Nat.sub_sub]
  exact stack

theorem post_caller_word {base : Val} {s t : Cpu} (e : EntryConditions link base s)
    (post : ShaReturn (entered link s) t) {k : Nat} (fit : k ≤ 6) :
    t.mem.readSize .q (spillAddress s k) = (callMemory s).readSize .q (spillAddress s k) := by
  apply read_word_unchanged
  intro j hj
  have h := spill_byte_nat e (by omega : k ≤ 12) hj
  have q := e.digestSeparate
  have lower := e.stackLower
  apply post_frame_read e post
  · unfold outside
    rw [h]
    omega
  · unfold outside
    rw [h]
    omega

theorem post_image {base : Val} {s t : Cpu} (e : EntryConditions link base s)
    (post : ShaReturn (entered link s) t) : memoryBytes t.mem base (image link).length = image link := by
  refine (bytes_agree _ _ _ _ ?_).trans e.imageLoaded
  intro i hi
  have ⟨ssep, qsep⟩ := e.codeSeparate i hi
  have lower := e.stackLower
  rw [post_frame_read e post qsep (by unfold outside at *; omega)]
  apply call_memory_outside e
  unfold outside at *
  omega

end Quic.TlsHash.X86_64
