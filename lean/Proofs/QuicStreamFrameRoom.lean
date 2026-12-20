import Proofs.QuicStreamFramePutSlots

namespace Quic.StreamFrame.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt subvalid)

def widthWord (q : Request) (fit : representable q) (j : Field) :=
  BitVec.ofNat 64 (j.encoded q fit).length

def headerWord (q : Request) (fit : representable q) := BitVec.ofNat 64 (overhead q fit)
def roomWord (q : Request) := BitVec.ofNat 64 q.room
def spare (q : Request) (fit : representable q) := q.room - overhead q fit
def spareWord (q : Request) (fit : representable q) := BitVec.ofNat 64 (spare q fit)
def countWord (q : Request) := BitVec.ofNat 64 q.count
def startWord (q : Request) := BitVec.ofNat 64 q.start
def finWord (v : Bool) : Address := if v then 1 else 0

variable {q : Request} {fit : representable q} {p : Profile} {b : Buffers}
    {m t : Bytes} {slots : List (Nat × Address)}

theorem headerSum (q : Request) (fit : representable q) :
    widthWord q fit .streamID + widthWord q fit .streamOffset + 3 = headerWord q fit := by
  rw [widthWord,widthWord,Field.length,Field.length,headerWord,overhead,
    Nat.add_assoc,Nat.add_comm 3,BitVec.ofNat_add,BitVec.ofNat_add]
  rfl

theorem headerNat (q : Request) (fit : representable q) :
    (headerWord q fit).toNat = overhead q fit := by
  have := overheadBound q fit
  rw [headerWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem roomNat (q : Request) : (roomWord q).toNat = q.room := by
  have := q.roomBound
  rw [roomWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem spareNat (q : Request) (fit : representable q) : (spareWord q fit).toNat = spare q fit := by
  have := q.roomBound
  rw [spareWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold spare;omega)]

theorem subtraction (ok : overhead q fit ≤ q.room) :
    roomWord q - headerWord q fit = spareWord q fit := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def,roomNat,headerNat];exact ok),
    roomNat,headerNat,spareNat]
  rfl

theorem selectedAll (ok : q.count ≤ spare q fit) :
    (plan q fit).count = q.count ∧ (plan q fit).fin = q.fin := by
  unfold spare at ok
  simp [plan,Nat.min_eq_left ok]

theorem selectedSome (short : spare q fit < q.count) :
    (plan q fit).count = spare q fit ∧ (plan q fit).fin = false := by
  unfold spare at short ⊢
  simp [plan,Nat.min_eq_right (Nat.le_of_lt short),Nat.ne_of_lt short]

theorem smallAnswer (m : Bytes) (allowed : admitted b.q = true) (h : representable b.q)
    (active : ¬empty b.q) (short : b.q.room < minimum b.q h) :
    answer b m = .tooSmall := by
  have bad : b.q.room < overhead b.q h ∨ b.q.room = overhead b.q h ∧ 0 < b.q.count := by
    unfold minimum at short
    split at short <;> omega
  unfold empty at active
  simp only [answer,outcome,reference,allowed,Bool.not_true,Bool.false_eq_true,if_false,
    dif_pos h,Bool.not_eq_true',if_neg active,if_pos bad]

structure RequestWords (b : Buffers) (t : Bytes) : Prop where
  room : wordAt t (b.request+48) = roomWord b.q
  start : wordAt t (b.request+56) = startWord b.q
  fin : wordAt t (b.request+8) = finWord b.q.fin
  count : wordAt t (b.request+16) = countWord b.q
  bounded : b.q.count < 2^64

theorem Installed.requestWords (bank : Installed p b m t slots) (g : Geometry p b)
    {prior : Word} (fields : Inputs b prior)
    (source : ∀ v : Address, v.toNat+8 ≤ 2^64 → prior v = wordView m v) :
    RequestWords b t := by
  have eq (d : Nat) (fit : d+8 ≤ 64) :
      wordAt t (b.request+BitVec.ofNat 64 d) = prior (b.request+BitVec.ofNat 64 d) :=
    bank.requestWord (after := wordAt t) g source (fun _ _ => rfl) (g.requestRead fit)
  have pack {v : Address} {n : Nat} (h : v.toNat = n) : v = BitVec.ofNat 64 n := by
    rw [← h,BitVec.ofNat_toNat,BitVec.setWidth_eq]
  refine ⟨(eq 48 (by decide)).trans (pack fields.room),(eq 56 (by decide)).trans (pack fields.start),
    (eq 8 (by decide)).trans fields.fin,(eq 16 (by decide)).trans (pack fields.count),?_⟩
  rw [← fields.count]
  exact BitVec.isLt _

theorem Field.widthValid (j : Field) (g : Geometry p b) : (j.out p b).toNat+8 ≤ 2^64 :=
  subvalid (j.outValid g) (includes (by change 8 ≤ 16;decide))

end Quic.StreamFrame.Registered
