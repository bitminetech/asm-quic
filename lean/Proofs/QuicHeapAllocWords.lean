import Proofs.QuicHeapAllocLists

namespace Quic.HeapAlloc.Carve
set_option maxHeartbeats 900000
set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false

variable {mem : Bytes} {extent top base want order n : Nat} {bs : List Block} {b c : Block}

variable {a v size : Nat} {w x : Write} {ws : List Write}

def apart (w x : Write) := w.offset + w.width ≤ x.offset ∨ x.offset + x.width ≤ w.offset
def reads (m : Bytes) (w : Write) := readLE m w.offset w.width = w.value
def run (m : Bytes) (ws : List Write) := ws.foldl (fun s w => w.apply s) m

theorem read8 (s : Bytes) (a : Nat) :
    readLE s a 8 =
      (s (a+0)).toNat + 256 * ((s (a+1)).toNat + 256 * ((s (a+2)).toNat +
      256 * ((s (a+3)).toNat + 256 * ((s (a+4)).toNat + 256 * ((s (a+5)).toNat +
      256 * ((s (a+6)).toNat + 256 * (s (a+7)).toNat)))))) := rfl

theorem read4 (s : Bytes) (a : Nat) :
    readLE s a 4 = (s (a+0)).toNat + 256 * ((s (a+1)).toNat +
      256 * ((s (a+2)).toNat + 256 * (s (a+3)).toNat)) := rfl

theorem writeAt (s : Bytes) (a len v i : Nat) (hi : i < len) :
    ((Write.mk a len v).apply s (a+i)).toNat = v / 2^(8*i) % 256 := by
  simp [Write.apply,EthLib.Base.ByteOrder.toLE,Nat.shiftRight_eq_div_pow,hi,
    show a+i < a+len by omega,Vector.getD]

theorem readWritten (s : Bytes) (w : Write) (width : w.width = 4 ∨ w.width = 8)
    (fits : w.value < 2^(8*w.width)) : reads (w.apply s) w := by
  obtain ⟨a,len,v⟩ := w
  change len = 4 ∨ len = 8 at width
  change v < 2^(8*len) at fits
  change readLE _ a len = v
  rcases width with rfl|rfl
  · rw [read4]
    simp (disch := decide) only [writeAt]
    simp only [Nat.reduceMul,Nat.reducePow] at *
    omega
  · rw [read8]
    simp (disch := decide) only [writeAt]
    simp only [Nat.reduceMul,Nat.reducePow] at *
    omega

theorem readOther (s : Bytes) (sep : apart w x) :
    readLE (x.apply s) w.offset w.width = readLE s w.offset w.width := by
  unfold readLE
  congr 1
  apply Vector.ext
  intro j hj
  simp only [Vector.getElem_ofFn,Write.apply]
  rw [if_neg (by unfold apart at sep;omega)]

theorem maintained (s : Bytes) (ok : ∀ x ∈ ws, (x.width = 4 ∨ x.width = 8) ∧ x.value < 2^(8*x.width))
    (safe : ∀ x ∈ ws, apart w x ∨ w = x) (init : reads s w ∨ w ∈ ws) :
    reads (run s ws) w := by
  induction ws generalizing s with
  | nil => exact init.resolve_right (by simp)
  | cons x xs ih =>
    apply ih (x.apply s) (fun y hy => ok _ (List.mem_cons_of_mem _ hy)) (fun y hy => safe _ (List.mem_cons_of_mem _ hy))
    rcases safe x List.mem_cons_self with sep|rfl
    · rcases init with before|present
      · exact .inl ((readOther s sep).trans before)
      rcases List.mem_cons.mp present with eq|hit
      · subst x;unfold apart at sep;have width := (ok _ List.mem_cons_self).1;omega
      exact .inr hit
    · obtain ⟨width,fits⟩ := ok _ List.mem_cons_self
      exact .inl (readWritten _ _ width fits)

end Quic.HeapAlloc.Carve
