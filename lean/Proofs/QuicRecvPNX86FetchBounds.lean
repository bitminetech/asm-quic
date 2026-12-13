import Proofs.QuicRecvPNX86CalleeFetch
import Proofs.QuicRecvPNX86_64Determinism

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

private theorem insertDecodeWidth (bs : List UInt8) {i : Instr} :
    Quic.RangeInsert.X86_64.decode bs = some i → 0 < i.len ∧ i.len ≤ bs.length := by
  rw [Quic.RangeInsert.X86_64.decode.eq_def]
  split <;> intro h <;> cases h <;> simp only [List.length_cons] <;> exact ⟨by decide, by omega⟩

private theorem removeDecodeWidth (bs : List UInt8) {i : Instr} :
    Quic.RangeRemove.X86_64.decode bs = some i → 0 < i.len ∧ i.len ≤ bs.length := by
  unfold Quic.RangeRemove.X86_64.decode
  split <;> intro h <;> cases h <;> simp only [List.length_cons] <;> exact ⟨by decide, by omega⟩

private theorem memDropWhile {α : Type} {p : α → Bool} {xs : List α} {x : α}
    (member : x ∈ xs.dropWhile p) : x ∈ xs := by
  rw [← List.takeWhile_append_dropWhile (p := p) (l := xs), List.mem_append]
  exact Or.inr member

private theorem relativeFits {base pc : Address} {size width : Nat}
    (valid : (⟨base,size⟩ : Region).Valid) (positive : 0 < width)
    (bounded : (pc-base).toNat + width ≤ size) :
    Fits ⟨base,size⟩ pc width ∧ (⟨base,size⟩ : Region).Contains pc := by
  let off := (pc-base).toNat
  have pcEq : pc = addr base off := by
    change pc = base + BitVec.ofNat 64 (pc-base).toNat
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm base, BitVec.sub_add_cancel]
  have value : (addr base off).toNat = base.toNat + off :=
    addrValue _ _ (by
      change base.toNat + size ≤ 2^64 at valid
      change off + width ≤ size at bounded
      omega)
  constructor
  · change base.toNat ≤ pc.toNat ∧ pc.toNat + width ≤ base.toNat + size
    rw [pcEq, value]
    change off + width ≤ size at bounded
    omega
  · change base.toNat ≤ pc.toNat ∧ pc.toNat < base.toNat + size
    rw [pcEq, value]
    change off + width ≤ size at bounded
    omega

private theorem receiverBounds {base : Address} {s : Cpu} {i : Instr}
    (valid : (⟨base, Linked.recvX86.bytes.length⟩ : Region).Valid)
    (found : fetchReceiver base s = some i) :
    Fits ⟨base, Linked.recvX86.bytes.length⟩ s.rip i.len ∧
      (⟨base, Linked.recvX86.bytes.length⟩ : Region).Contains s.rip := by
  unfold fetchReceiver at found
  split at found
  · simp at found
  · rename_i off bs inst row
    split at found
    · cases found
      have mem := List.mem_of_find?_eq_some row
      have check : ∀ r ∈ receiverEncodings, 0 < r.2.2.len ∧
          r.1 + r.2.2.len ≤ Linked.recvX86.bytes.length := by decide +kernel
      obtain ⟨positive, bound⟩ := check _ mem
      have offEq := List.find?_some row
      simp only [beq_iff_eq] at offEq
      exact relativeFits valid positive (offEq ▸ bound)
    · simp at found

private theorem leafBounds {base : Address} {s : Cpu} {i : Instr} {code : Linked.Code}
    {decode : List UInt8 → Option Instr}
    (valid : (⟨base, code.bytes.length⟩ : Region).Valid)
    (sorted : ∀ n ∈ code.starts, n ≤ code.bytes.length)
    (width : ∀ bs {j}, decode bs = some j → 0 < j.len ∧ j.len ≤ bs.length)
    (found : fetchLeafAt base code decode s = some i) :
    Fits ⟨base, code.bytes.length⟩ s.rip i.len ∧
      (⟨base, code.bytes.length⟩ : Region).Contains s.rip := by
  let off := (s.rip-base).toNat
  unfold fetchLeafAt at found
  dsimp only at found
  split at found
  · simp at found
  · rename_i head tail cut
    have headMem : head ∈ code.starts := by
      apply memDropWhile (p := (· != off))
      rw [cut]
      exact List.mem_cons_self
    have headEq : head = off := by
      have h := List.head?_dropWhile_not (p := (· != off)) (l := code.starts)
      rw [cut] at h
      simpa using h
    have atMost : tail.head?.getD code.bytes.length ≤ code.bytes.length := by
      cases tail with
      | nil => exact Nat.le_refl _
      | cons k ks =>
        apply sorted
        apply memDropWhile (p := (· != off))
        rw [cut]
        simp
    have start : off ≤ code.bytes.length := headEq ▸ sorted head headMem
    obtain ⟨positive, size⟩ := width _ found
    simp only [liveBytes, List.length_map, List.length_range] at size
    exact relativeFits valid positive (by change off + i.len ≤ _; omega)


theorem fetchBounds {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} {i : Instr} (fetched : fetch l s = some i) :
    ∃ r ∈ codeRegions l, Fits r (observe i s).fetch (observe i s).fetchWidth ∧ r.Contains (observe i s).pc := by
  have fields : (observe i s).fetch = s.rip ∧ (observe i s).fetchWidth = i.len ∧
      (observe i s).pc = s.rip := by
    unfold observe
    split <;> exact ⟨rfl, rfl, rfl⟩
  rw [fields.1, fields.2.1, fields.2.2, x86CodeRegions]
  have valid (r : Region) (member : r ∈ [receiverRegion l, insertRegion l, removeRegion l]) : r.Valid := by
    apply loaded.geom.valid
    simp [x86CodeRegions, member]
  have insertCode : Linked.insertCode os.profile = Linked.insertX86 := by cases os <;> rfl
  have removeCode : Linked.removeCode os.profile = Linked.removeX86 := by cases os <;> rfl
  unfold fetch at fetched
  rw [insertCode, removeCode] at fetched
  cases wrapper : fetchReceiver l.actualEntry s with
  | some inst =>
    rw [wrapper] at fetched
    cases fetched
    exact ⟨receiverRegion l, by simp, receiverBounds (valid (receiverRegion l) (by simp)) wrapper⟩
  | none =>
    rw [wrapper] at fetched
    change Option.orElse (fetchLeafAt (Linked.insertEntry l) Linked.insertX86 insertDecode s)
      (fun _ => fetchLeafAt (Linked.removeEntry l) Linked.removeX86 removeDecode s) = some i at fetched
    cases inserted : fetchLeafAt (Linked.insertEntry l) Linked.insertX86 insertDecode s with
    | some inst =>
      rw [inserted] at fetched
      cases fetched
      exact ⟨insertRegion l, by simp, leafBounds (valid (insertRegion l) (by simp)) (by decide +kernel) insertDecodeWidth inserted⟩
    | none =>
      rw [inserted] at fetched
      exact ⟨removeRegion l, by simp, leafBounds (valid (removeRegion l) (by simp)) (by decide +kernel) removeDecodeWidth fetched⟩

theorem executionFetchBounds {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {es cs : _} {t : Cpu} (run : Executes l g.machine es cs t) :
    ∀ e ∈ es, ∃ r ∈ codeRegions l, Fits r e.fetch e.fetchWidth ∧ r.Contains e.pc := by
  generalize g.machine = s at run
  induction run with
  | done => simp
  | next _ _ fetched _ ih =>
    intro e mem
    rcases List.mem_cons.mp mem with eq | remainder
    · subst e
      exact fetchBounds loaded fetched
    · exact ih _ remainder

end Quic.RecvPN.X86_64
