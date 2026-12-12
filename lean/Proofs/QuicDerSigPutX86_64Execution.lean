import Expected.QuicDerSigPutX86_64Baseline
import Proofs.QuicDerIntPutX86_64

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace Quic.DerSigPut.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.DerIntPut (Access address address_add address_nat contains_address region)

theorem append {base integer es fs s u t}
    (left : Executes base integer es s u) (right : Executes base integer fs u t) :
    Executes base integer (es ++ fs) s t := by
  induction left with
  | stop => exact right
  | next live load _ ih => exact .next live load (ih right)

theorem observe_pc (inst : Instr) (s : Cpu) : (observe inst s).pc = s.rip := by
  unfold observe
  split <;> try rfl
  unfold Quic.DerIntPut.X86_64.observe
  split <;> rfl

theorem unique {base integer es fs s t u target}
    (left : Executes base integer es s t) (right : Executes base integer fs s u)
    (returned : t.rip = target) (returned' : u.rip = target)
    (first : ∀ e ∈ es, e.pc ≠ target) (first' : ∀ e ∈ fs, e.pc ≠ target) :
    es = fs ∧ t = u := by
  induction left generalizing fs u with
  | stop =>
    cases right with
    | stop => exact ⟨rfl, rfl⟩
    | @next _ state _ instruction _ _ _ =>
      exfalso
      apply first' _ (List.mem_cons_self)
      simpa only [observe_pc] using returned
  | @next _ state _ instruction live loaded tail ih =>
    cases right with
    | stop => exact (first (observe instruction state) (by simp) ((observe_pc _ _).trans returned')).elim
    | next _ loaded' tail' =>
      obtain rfl := Option.some.inj (loaded.symm.trans loaded')
      obtain ⟨rfl, rfl⟩ := ih tail' returned returned' (fun e he => first e (by simp [he]))
        (fun e he => first' e (by simp [he]))
      exact ⟨rfl, rfl⟩

def offset (i : Fin table.length) : Nat := table[i].1
def inst (i : Fin table.length) : Instr := table[i].2

private theorem findBound (i : Fin table.length) :
    offset i + (inst i).len ≤ imageX86_64.length :=
  (by decide : ∀ i : Fin table.length, offset i + (inst i).len ≤ imageX86_64.length) i

private theorem findExact (i : Fin table.length) :
    table.find? (fun r => r.1 = offset i) = some (offset i, inst i) :=
  (by decide : ∀ i : Fin table.length,
    table.find? (fun r => r.1 = offset i) = some (offset i, inst i)) i

private theorem imageSlice (i : Fin table.length) :
    (List.range (inst i).len).map (fun j => imageX86_64[offset i + j]!) =
      (imageX86_64.drop (offset i)).take (inst i).len :=
  (by decide : ∀ i : Fin table.length,
    (List.range (inst i).len).map (fun j => imageX86_64[offset i + j]!) =
      (imageX86_64.drop (offset i)).take (inst i).len) i

theorem fetchImage {base integer : Address} {s : Cpu} (img : HasImage base s.mem)
    (i : Fin table.length) (pc : s.rip = address base (offset i)) :
    fetch base integer s = some (inst i) := by
  have ptr : s.rip - base = BitVec.ofNat 64 (offset i) := by
    rw [pc]
    unfold address
    bv_omega
  have less : offset i < 2 ^ 64 := by
    have bound := findBound i
    change offset i + (inst i).len ≤ 105 at bound
    omega
  have bytes : (List.range (inst i).len).map
      (fun j => UInt8.ofBitVec (s.mem.read (address s.rip j))) =
      (List.range (inst i).len).map (fun j => imageX86_64[offset i + j]!) := by
    apply List.map_congr_left
    intro j hj
    have h := List.mem_range.mp hj
    have bound := findBound i
    rw [pc, address_add, img _ (by omega)]
  unfold fetch fetchWrapper
  rw [ptr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt less, findExact]
  change ((if (List.range (inst i).len).map
    (fun j => UInt8.ofBitVec (s.mem.read (address s.rip j))) =
    (imageX86_64.drop (offset i)).take (inst i).len then some (inst i) else none).orElse
      (fun _ => Quic.DerIntPut.X86_64.fetch integer s)) = some (inst i)
  rw [bytes, imageSlice, if_pos rfl]
  rfl

private theorem offsetPC (base pc : Address) : address base (pc - base).toNat = pc := by
  rw [address, BitVec.ofNat_toNat]
  bv_omega

theorem noWrapperFetch {base : Address} {s : Cpu}
    (valid : (region base imageX86_64.length).Valid)
    (outside : ¬ (region base imageX86_64.length).Contains s.rip) :
    fetchWrapper base s = none := by
  have noneFound : table.find? (fun r => r.1 = (s.rip - base).toNat) = none := by
    apply List.find?_eq_none.mpr
    intro row member found
    have bound := (by decide : ∀ r ∈ table, r.1 < imageX86_64.length) row member
    have eq : row.1 = (s.rip - base).toNat := of_decide_eq_true found
    apply outside
    have inside := contains_address valid bound
    rw [eq, offsetPC] at inside
    exact inside
  unfold fetchWrapper
  rw [noneFound]
  rfl

private def wrapperAction (i : Instr) : Bool :=
  match i.op with
  | .mov .q (.reg _) (.mem _) | .bin .add .q (.reg _) (.mem _) | .call _ => true
  | _ => false

open Quic.DerIntPut.X86_64 (width encodings offsets decode) in
theorem integerFetch {base : Address} {s : Cpu} {i : Instr}
    (valid : (region base 95).Valid) (fetched : Quic.DerIntPut.X86_64.fetch base s = some i) :
    (region base 95).Contains s.rip ∧
    observe i s = Quic.DerIntPut.X86_64.observe i s := by
  let off := (s.rip - base).toNat
  have mem : off ∈ offsets := by
    by_cases present : off ∈ offsets
    · exact present
    · have zero : width off = 0 := by
        simp only [width, List.idxOf_eq_length present]
        rfl
      change decode ((List.range (width off)).map _) = some i at fetched
      rw [zero] at fetched
      change (none : Option Instr) = some i at fetched
      cases fetched
  have bound := (by decide : ∀ i ∈ offsets, i < 95) off mem
  refine ⟨?_, ?_⟩
  · simpa only [off, offsetPC] using contains_address valid bound
  · let bs := (List.range (width off)).map (fun j => UInt8.ofBitVec (s.mem.read (address s.rip j)))
    change (encodings.find? (fun row => row.1 == bs)).map Prod.snd = some i at fetched
    cases found : encodings.find? (fun row => row.1 == bs) with
    | none => simp [found] at fetched
    | some row =>
      rw [found, Option.map_some] at fetched
      obtain rfl := Option.some.inj fetched
      have action := (by decide : ∀ row ∈ encodings, wrapperAction row.2 = false)
        row (List.mem_of_find?_eq_some found)
      unfold observe
      split <;> simp_all [wrapperAction]

theorem liftInteger {base integer : Address} {s t : Cpu} {es : List Access}
    (baseValid : (region base imageX86_64.length).Valid)
    (integerValid : (region integer 95).Valid)
    (apart : (region base imageX86_64.length).Disjoint (region integer 95))
    (run : Quic.DerIntPut.X86_64.Executes integer es s t) :
    Executes base integer es s t := by
  induction run with
  | stop => exact .stop _
  | next live load _ ih =>
    obtain ⟨inside, obs⟩ := integerFetch integerValid load
    rw [← obs]
    apply Executes.next live _ ih
    rw [fetch, noWrapperFetch baseValid (fun inWrapper => apart _ inWrapper inside)]
    exact load

end Quic.DerSigPut.X86_64
