import Models.QuicDerSigGetX86_64
import Proofs.QuicDerIntGetBaseline

set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

namespace Quic.DerSigGet.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.DerIntGet (Access address address_add)

theorem append {base integer es fs s u t}
    (left : Executes base integer es s u) (right : Executes base integer fs u t) :
    Executes base integer (es ++ fs) s t := by
  induction left with
  | stop => exact right
  | next live load _ ih => exact .next live load (ih right)

theorem observe_pc (inst : Instr) (s : Cpu) : (observe inst s).pc = s.rip := by
  unfold observe
  split <;> try rfl
  unfold Quic.DerIntGet.X86_64.observe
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
    change offset i + (inst i).len ≤ 210 at bound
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
      (fun _ => Quic.DerIntGet.X86_64.fetch integer s)) = some (inst i)
  rw [bytes, imageSlice, if_pos rfl]
  rfl

theorem partitions : instructions.length = offsetsX86_64.length ∧
    (instructions.map Instr.len).scanl Nat.add 0 = offsetsX86_64 ++ [imageX86_64.length] := by
  decide +kernel

end Quic.DerSigGet.X86_64
