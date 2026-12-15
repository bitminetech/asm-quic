import Proofs.QuicOnCloseValues

namespace Quic.OnClose
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile)
open Quic.Lookup (atByte Within member disp)
open Quic.PTOPeriodUncapped (extent connectionSize)
variable {p : Profile} {c : Data p}
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

abbrev Store := Address × Address
def ordered (xs : List Store) (n : Nat) (lo hi : List Store) : List Store :=
  let rest := xs.drop n
  xs.take n ++ lo ++ rest.take 1 ++ hi ++ rest.drop 1

theorem inOrder {xs lo hi : List Store} {n : Nat} {x : Store} :
    x ∈ ordered xs n lo hi ↔ x ∈ xs ∨ x ∈ lo ∨ x ∈ hi := by
  have split (ys : List Store) (i : Nat) : x ∈ ys.take i ∨ x ∈ ys.drop i ↔ x ∈ ys := by
    rw [← List.mem_append,List.take_append_drop]
  simp only [ordered,List.mem_append]
  have a := split xs n
  have b := split (xs.drop n) 1
  grind

def Temp (c : Data p) (a : Address) := ∃ i : Nat, i < 6 ∧ a = atByte c.closeStack.base (8*i)

structure Plan (c : Data p) (xs : List Store) : Prop where
  all : ∀ x ∈ changes c, x ∈ xs
  only : ∀ x ∈ xs, x ∈ changes c ∨ Temp c x.1

theorem planned (n : Nat) {lo hi : List Store}
    (left : ∀ x ∈ lo, Temp c x.1) (right : ∀ x ∈ hi, Temp c x.1) :
    Plan c (ordered (changes c) n lo hi) := by
  refine ⟨fun _ mem => inOrder.mpr (.inl mem),?_⟩
  intro x hx
  rcases inOrder.mp hx with h|h|h
  · exact .inl h
  · exact .inr (left x h)
  · exact .inr (right x h)

theorem changeSet (yes : c.active) :
    changes c = ConnClose.connectionWrites c.conn (request c.selected c.error c.now) := by
  rw [changes,resolution,if_neg yes.1]
  cases request c.selected c.error c.now <;> rfl

def offsets (v : ConnClose.Transition) : List Address :=
  [80] ++ v.reason.toList.map (fun _ => 88) ++ [8,72,0x8f8,0x920,0x900,0x928]

theorem locations (a : Address) (v : ConnClose.Transition) :
    (ConnClose.connectionWrites a (some v)).map Prod.fst = (offsets v).map (a + ·) := by
  cases v with
  | mk _ _ _ r _ => cases r <;> rfl

theorem unique (yes : c.active) : ((changes c).map Prod.fst).Nodup := by
  rw [changeSet yes]
  cases request c.selected c.error c.now with
  | none => exact List.nodup_nil
  | some v =>
    rw [locations]
    have good : (offsets v).Nodup := by
      unfold offsets
      cases v.reason <;> simp <;> decide
    exact good.map (c.conn + ·) (by intro x y ne h;change c.conn+x = c.conn+y at h;bv_omega)

theorem flagListed (yes : c.active) : ∃ v, (c.flagAddr,v) ∈ changes c := by
  rw [changeSet yes,request,ConnClose.reference,if_neg (Nat.not_le.mpr yes.2)]
  refine ⟨(c.selected.flags ||| 1024) ||| 516,?_⟩
  simp [ConnClose.connectionWrites,ConnClose.flagsOffset,Data.flagAddr,Data.conn]

theorem slotLocation (yes : c.active) {x : Store} (mem : x ∈ changes c) :
    ∃ i : Nat, i < 315 ∧ x.1 = atByte c.conn (8*i) := by
  have hit := List.mem_map_of_mem (f := Prod.fst) mem
  rw [changeSet yes] at hit
  cases eq : request c.selected c.error c.now with
  | none => rw [eq] at hit;cases hit
  | some v =>
    rw [eq,locations] at hit
    obtain ⟨j,hj,eqj⟩ := List.mem_map.mp hit
    have ok : j ∈ ([80,88,8,72,0x8f8,0x920,0x900,0x928] : List Address) := by
      unfold offsets at hj
      cases h : v.reason <;> simp [h] at hj ⊢ <;> grind
    rw [← eqj]
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact ⟨10,by decide,rfl⟩
    · exact ⟨11,by decide,rfl⟩
    · exact ⟨1,by decide,rfl⟩
    · exact ⟨9,by decide,rfl⟩
    · exact ⟨287,by decide,rfl⟩
    · exact ⟨292,by decide,rfl⟩
    · exact ⟨288,by decide,rfl⟩
    · exact ⟨293,by decide,rfl⟩

end Quic.OnClose
