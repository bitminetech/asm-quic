import Proofs.QuicDerIntGetBaseline

set_option linter.unusedSimpArgs false

namespace Quic.DerIntGet

abbrev ListByte (xs : List UInt8) (i : Nat) : UInt8 := xs[i]?.getD 0

inductive Path where
  | needNext | needMagnitude | offset | short | tag | empty | long | truncated
  | negative | zero | unnecessary | oversized
  | accepted (protectedSign : Bool)
  deriving DecidableEq

def Public.octet (p : Public) (i : Nat) := ListByte p.bytes (p.start + i)
def Public.lengthOctet (p : Public) := (p.octet 1).toNat
def Public.skip (p : Public) : Nat := if p.lengthOctet = 33 then 1 else 0
def Public.copyCount (p : Public) : Nat := p.lengthOctet - p.skip
def Public.zeroCount (p : Public) : Nat := 32 - p.copyCount
def Public.endOffset (p : Public) : Nat := p.start + 2 + p.lengthOctet
def Public.copyOffset (p : Public) : Nat := p.start + 2 + p.skip

def path (p : Public) : Path :=
  if p.nextCapacity < 8 then .needNext
  else if p.magnitudeCapacity < 32 then .needMagnitude
  else if p.count < p.start then .offset
  else if p.count - p.start < 3 then .short
  else if p.octet 0 ≠ 2 then .tag
  else if p.lengthOctet = 0 then .empty
  else if 33 < p.lengthOctet then .long
  else if p.count - p.start - 2 < p.lengthOctet then .truncated
  else if 128 ≤ (p.octet 2).toNat then .negative
  else if p.octet 2 = 0 then
    if p.lengthOctet = 1 then .zero
    else if (p.octet 3).toNat < 128 then .unnecessary
    else .accepted true
  else if 32 < p.lengthOctet then .oversized
  else .accepted false

def Path.readCount : Path → Nat
  | .needNext | .needMagnitude | .offset | .short => 0
  | .tag => 1
  | .empty | .long | .truncated => 2
  | .negative | .zero | .oversized | .accepted false => 3
  | .unnecessary | .accepted true => 4

def Path.writesNext : Path → Bool
  | .needNext | .needMagnitude => false
  | _ => true

theorem path_reads (p : Public) {i : Nat} (hi : i < (path p).readCount) :
    p.start + i < p.count := by
  by_cases nextSmall : p.nextCapacity < 8
  · simp [path, nextSmall, Path.readCount] at hi <;> omega
  · by_cases magnitudeSmall : p.magnitudeCapacity < 32
    · simp [path, nextSmall, magnitudeSmall, Path.readCount] at hi <;> omega
    · by_cases badOffset : p.count < p.start
      · simp [path, nextSmall, magnitudeSmall, badOffset, Path.readCount] at hi <;> omega
      · by_cases short : p.count - p.start < 3
        · simp [path, nextSmall, magnitudeSmall, badOffset, short, Path.readCount] at hi <;> omega
        · by_cases badTag : p.octet 0 ≠ 2
          · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, Path.readCount] at hi <;> omega
          · by_cases empty : p.lengthOctet = 0
            · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, Path.readCount] at hi <;> omega
            · by_cases long : 33 < p.lengthOctet
              · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, Path.readCount] at hi <;> omega
              · by_cases truncated : p.count - p.start - 2 < p.lengthOctet
                · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, Path.readCount] at hi <;> omega
                · by_cases negative : 128 ≤ (p.octet 2).toNat
                  · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, Path.readCount] at hi <;> omega
                  · by_cases leading : p.octet 2 = 0
                    · by_cases zero : p.lengthOctet = 1
                      · have room : p.count - p.start - 2 ≠ 0 := by omega
                        simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, leading, zero, room, Path.readCount] at hi <;> omega
                      · by_cases unnecessary : (p.octet 3).toNat < 128
                        · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, zero, unnecessary, Path.readCount] at hi <;> omega
                        · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, zero, unnecessary, Path.readCount] at hi <;> omega
                    · by_cases oversized : 32 < p.lengthOctet
                      · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, oversized, Path.readCount] at hi <;> omega
                      · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, oversized, Path.readCount] at hi <;> omega

theorem path_next (p : Public) (h : (path p).writesNext) :
    8 ≤ p.nextCapacity := by
  by_cases hc : p.nextCapacity < 8
  · simp only [path, if_pos hc, Path.writesNext, Bool.false_eq_true] at h
  · omega

theorem path_accept (p : Public) (sgn : Bool) (h : path p = .accepted sgn) :
    8 ≤ p.nextCapacity ∧ 32 ≤ p.magnitudeCapacity ∧
    0 < p.copyCount ∧ p.copyCount ≤ 32 ∧
    p.zeroCount + p.copyCount = 32 ∧ p.copyOffset + p.copyCount = p.endOffset ∧
    p.endOffset ≤ p.count := by
  by_cases nextSmall : p.nextCapacity < 8
  · simp [path, nextSmall] at h
  · by_cases magnitudeSmall : p.magnitudeCapacity < 32
    · simp [path, nextSmall, magnitudeSmall] at h
    · by_cases badOffset : p.count < p.start
      · simp [path, nextSmall, magnitudeSmall, badOffset] at h
      · by_cases short : p.count - p.start < 3
        · simp [path, nextSmall, magnitudeSmall, badOffset, short] at h
        · by_cases badTag : p.octet 0 ≠ 2
          · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag] at h
          · by_cases empty : p.lengthOctet = 0
            · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty] at h
            · by_cases long : 33 < p.lengthOctet
              · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long] at h
              · by_cases truncated : p.count - p.start - 2 < p.lengthOctet
                · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated] at h
                · by_cases negative : 128 ≤ (p.octet 2).toNat
                  · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative] at h
                  · by_cases leading : p.octet 2 = 0
                    · by_cases zero : p.lengthOctet = 1
                      · have room : p.count - p.start - 2 ≠ 0 := by omega
                        simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, leading, zero, room] at h
                      · by_cases unnecessary : (p.octet 3).toNat < 128
                        · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, zero, unnecessary] at h
                        · simp [Public.copyCount, Public.skip, Public.zeroCount, Public.copyOffset, Public.endOffset] <;> split <;> omega
                    · by_cases oversized : 32 < p.lengthOctet
                      · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, oversized] at h
                      · simp [Public.copyCount, Public.skip, Public.zeroCount, Public.copyOffset, Public.endOffset] <;> split <;> omega

def plannedMagnitude (p : Public) : List UInt8 :=
  List.replicate p.zeroCount 0 ++ (p.bytes.drop p.copyOffset).take p.copyCount

def plannedResult (p : Public) : Nat × Option Result :=
  match path p with
  | .needNext | .needMagnitude => (1, none)
  | .accepted _ => (0, some ⟨p.endOffset, some (plannedMagnitude p)⟩)
  | _ => (0, some ⟨0, none⟩)

def scan (suffix : List UInt8) : Option (Nat × List UInt8) :=
  let n := (ListByte suffix 1).toNat
  let hi := ListByte suffix 2
  if suffix.length < 3 ∨ ListByte suffix 0 ≠ 2 ∨ n = 0 ∨ 33 < n ∨
      suffix.length - 2 < n ∨ 128 ≤ hi.toNat then none
  else if (if hi = 0 then n = 1 ∨ (ListByte suffix 3).toNat < 128 else 32 < n) then none
  else
    let skip := if n = 33 then 1 else 0
    let copied := n - skip
    some (n + 2, List.replicate (32 - copied) 0 ++ (suffix.drop (2 + skip)).take copied)

private theorem replicate_append (n : Nat) (b : UInt8) (xs : List UInt8) :
    List.replicate n b ++ b :: xs = List.replicate (n + 1) b ++ xs := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

theorem parse_scan (suffix : List UInt8) : parse suffix = scan suffix := by
  rcases suffix with _ | ⟨tag, _ | ⟨length, _ | ⟨lead, tail⟩⟩⟩
  · rfl
  · rfl
  · simp [parse, scan, ListByte]
  · let n := length.toNat
    have hn : n = length.toNat := rfl
    change parse (tag :: length :: lead :: tail) = scan (tag :: length :: lead :: tail)
    have ht : (tag :: length :: lead :: tail).length - 2 = (lead :: tail).length := by simp
    have hcons : (tag :: length :: lead :: tail).length ≥ 3 := by simp
    simp only [parse, scan, ListByte, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, show ¬(tag :: length :: lead :: tail).length < 3 by omega, false_or, ht, ← hn]
    cases hn0 : n with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, Nat.add_one_ne_zero, false_or]
      by_cases bad : tag ≠ 2 ∨ (lead :: tail).length < k + 1 ∨ 33 < k + 1 ∨ 128 ≤ lead.toNat
      · have bad' : tag ≠ 2 ∨ 33 < k + 1 ∨ (lead :: tail).length < k + 1 ∨ 128 ≤ lead.toNat := by
          rcases bad with t | tl | tl | ts
          · exact .inl t
          · exact .inr (.inr (.inl tl))
          · exact .inr (.inl tl)
          · exact .inr (.inr (.inr ts))
        simp only [if_pos bad, if_pos bad']
      · have ht' : tag = 2 := Classical.byContradiction fun t => bad (.inl t)
        have hk : k + 1 ≤ (lead :: tail).length := by
          exact Nat.le_of_not_gt fun h => bad (.inr (.inl h))
        have hw : k + 1 ≤ 33 := Nat.le_of_not_gt fun h => bad (.inr (.inr (.inl h)))
        have hs : ¬128 ≤ lead.toNat := fun h => bad (.inr (.inr (.inr h)))
        have bad' : ¬(tag ≠ 2 ∨ 33 < k + 1 ∨ (lead :: tail).length < k + 1 ∨ 128 ≤ lead.toNat) :=
          fun h => bad (h.elim Or.inl (fun t => t.elim (fun h => .inr (.inr (.inl h)))
            (fun t => t.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inr h))))))
        simp only [if_neg bad, if_neg bad']
        by_cases z : lead = 0
        · simp only [z, if_true]
          cases k with
          | zero => simp
          | succ k =>
            cases tail with
            | nil => simp at hk
            | cons high tail =>
              by_cases badHigh : high.toNat < 128
              · simp [badHigh, ListByte]
              · have nOne : k + 1 + 1 ≠ 1 := by omega
                simp only [ListByte, nOne, List.take_succ_cons, false_or, List.getElem?_cons_zero,
                  Option.getD_some, badHigh, if_false]
                by_cases full : k + 1 + 1 = 33
                · have k31 : k = 31 := by omega
                  subst k
                  simp
                · have zcount : 32 - (k + 1 + 1) + 1 = 33 - (k + 1 + 1) := by omega
                  simp only [full, if_false, Nat.sub_zero, Nat.add_zero, List.drop_succ_cons, List.drop_zero]
                  simp only [List.take_succ_cons]
                  rw [replicate_append, zcount]
        · simp only [z, if_false]
          by_cases oversize : 32 < k + 1
          · simp [oversize]
          · have notFull : k + 1 ≠ 33 := by omega
            simp [oversize, notFull, List.take_succ_cons]

theorem result_plan (p : Public) (h : p.bytes.length = p.count) :
    result p = plannedResult p := by
  unfold result reference plannedResult
  rw [show p.bytes.take p.count = p.bytes from by rw [← h, List.take_length], parse_scan]
  simp only [scan, List.length_drop, ListByte, List.getElem?_drop, h]
  change (if p.nextCapacity < 8 ∨ p.magnitudeCapacity < 32 then _ else
    match (if p.count - p.start < 3 ∨ p.octet 0 ≠ 2 ∨ p.lengthOctet = 0 ∨
        33 < p.lengthOctet ∨ p.count - p.start - 2 < p.lengthOctet ∨
        128 ≤ (p.octet 2).toNat then none
      else if (if p.octet 2 = 0 then p.lengthOctet = 1 ∨ (p.octet 3).toNat < 128
        else 32 < p.lengthOctet) then none
      else some (p.lengthOctet + 2, _)) with
    | none => _
    | some (used, value) => (0, some (Result.mk (p.start + used) (some value)))) = _
  by_cases nextSmall : p.nextCapacity < 8
  · simp [path, nextSmall]
  · by_cases magnitudeSmall : p.magnitudeCapacity < 32
    · simp [path, nextSmall, magnitudeSmall]
    · have same (skip : Nat) : (p.bytes.drop p.start).drop (2 + skip) =
          p.bytes.drop (p.start + 2 + skip) := by rw [List.drop_drop, Nat.add_assoc]
      have assoc : p.start + (p.lengthOctet + 2) = p.endOffset := by
        unfold Public.endOffset
        omega
      by_cases badOffset : p.count < p.start
      · have short : p.count - p.start < 3 := by omega
        simp [path, nextSmall, magnitudeSmall, badOffset, short]
      · by_cases short : p.count - p.start < 3
        · simp [path, nextSmall, magnitudeSmall, badOffset, short, same, assoc, plannedMagnitude, Public.zeroCount, Public.copyCount, Public.copyOffset, Public.skip] <;> rfl
        · by_cases badTag : p.octet 0 ≠ 2
          · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, same, assoc, plannedMagnitude, Public.zeroCount, Public.copyCount, Public.copyOffset, Public.skip] <;> rfl
          · by_cases empty : p.lengthOctet = 0
            · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, same, assoc, plannedMagnitude, Public.zeroCount, Public.copyCount, Public.copyOffset, Public.skip] <;> rfl
            · by_cases long : 33 < p.lengthOctet
              · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, same, assoc, plannedMagnitude, Public.zeroCount, Public.copyCount, Public.copyOffset, Public.skip] <;> rfl
              · by_cases truncated : p.count - p.start - 2 < p.lengthOctet
                · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, same, assoc, plannedMagnitude, Public.zeroCount, Public.copyCount, Public.copyOffset, Public.skip] <;> rfl
                · by_cases negative : 128 ≤ (p.octet 2).toNat
                  · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, same, assoc, plannedMagnitude, Public.zeroCount, Public.copyCount, Public.copyOffset, Public.skip] <;> rfl
                  · by_cases leading : p.octet 2 = 0
                    · by_cases zero : p.lengthOctet = 1
                      · have room : p.count - p.start - 2 ≠ 0 := by omega
                        simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, leading, zero, room, same, assoc, plannedMagnitude, Public.zeroCount, Public.copyCount, Public.copyOffset, Public.skip]
                      · by_cases unnecessary : (p.octet 3).toNat < 128
                        · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, zero, unnecessary, same, assoc, plannedMagnitude, Public.zeroCount, Public.copyCount, Public.copyOffset, Public.skip] <;> rfl
                        · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, zero, unnecessary, same, assoc, plannedMagnitude, Public.zeroCount, Public.copyCount, Public.copyOffset, Public.skip] <;> rfl
                    · by_cases oversized : 32 < p.lengthOctet
                      · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, oversized, same, assoc, plannedMagnitude, Public.zeroCount, Public.copyCount, Public.copyOffset, Public.skip] <;> rfl
                      · simp [path, nextSmall, magnitudeSmall, badOffset, short, badTag, empty, long, truncated, negative, leading, oversized, same, assoc, plannedMagnitude, Public.zeroCount, Public.copyCount, Public.copyOffset, Public.skip] <;> rfl

end Quic.DerIntGet
