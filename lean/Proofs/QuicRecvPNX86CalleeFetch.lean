import Proofs.QuicRecvPNX86Walk

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr retPC)

set_option maxRecDepth 12000

theorem relativeAt (base : Word) {off : Nat} (bound : off < 2^64) :
    (addr base off - base).toNat = off := by
  unfold addr
  rw [BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

theorem liveSlice (m : Mem) (base : Word) (bytes : List UInt8)
    (img : HasImage m base bytes) {off n : Nat} (bound : off + n ≤ bytes.length) :
    liveBytes m (addr base off) n = (bytes.drop off).take n := by
  apply List.ext_getElem
  · simp [liveBytes, Nat.min_eq_left (show n ≤ bytes.length - off by omega)]
  · intro j hj _
    have fits : off + j < bytes.length := by simp only [liveBytes, List.length_map, List.length_range] at hj; omega
    rw [show (liveBytes m (addr base off) n)[j] =
      UInt8.ofBitVec (m.read (addr (addr base off) j)) by simp [liveBytes],
      address_add, img _ fits, List.getElem_take, List.getElem_drop]
    simp [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem fits]

theorem leafAddressFound (base : Word) (code : Linked.Code) (s : Cpu) {off n : Nat}
    (pc : s.rip = addr base off) (offBound : off < 2^64)
    (matchSite : ∃ rest, code.starts.dropWhile (· != off) = off :: rest ∧
      rest.head?.getD code.bytes.length - off = n)
    (bound : off + n ≤ code.bytes.length)
    (img : HasImage s.mem base code.bytes) (dec : List UInt8 → Option Instr) :
    fetchLeafAt base code dec s = dec ((code.bytes.drop off).take n) := by
  obtain ⟨tail, matched, len⟩ := matchSite
  unfold fetchLeafAt
  rw [pc, relativeAt base offBound]
  dsimp only
  rw [matched]
  simp only [len]
  rw [liveSlice _ _ _ img bound]

theorem receiverFetchApart (base : Word) (s : Cpu)
    (outside : ∀ off ∈ Linked.recvX86.starts, s.rip ≠ addr base off) :
    fetchReceiver base s = none := by
  unfold fetchReceiver
  cases h : receiverEncodings.find? (fun row => row.1 == (s.rip - base).toNat) with
  | none => rfl
  | some row =>
    exfalso
    have member := List.mem_of_find?_eq_some h
    have rel := beq_iff_eq.mp (List.find?_some (p := fun (r : Nat × List UInt8 × Instr) => r.1 == (s.rip - base).toNat) h)
    apply outside row.1
    · rw [← receiverStarts]
      exact List.mem_map_of_mem member
    · unfold addr
      rw [rel, BitVec.ofNat_toNat]
      bv_omega

theorem noLeafFetch (base : Word) (code : Linked.Code) (dec : List UInt8 → Option Instr)
    (s : Cpu) (outside : ∀ off ∈ code.starts, s.rip ≠ addr base off) :
    fetchLeafAt base code dec s = none := by
  unfold fetchLeafAt
  have notMember : (s.rip - base).toNat ∉ code.starts := by
    intro h
    exact outside _ h (by unfold addr; rw [BitVec.ofNat_toNat]; bv_omega)
  have eq : code.starts.dropWhile (· != (s.rip - base).toNat) = [] := by
    clear outside
    generalize code.starts = sites at notMember ⊢
    induction sites with
    | nil => rfl
    | cons n ns ih =>
      have apart : n ≠ (s.rip - base).toNat := fun e => notMember (e ▸ List.mem_cons_self)
      rw [List.dropWhile_cons_of_pos (p := fun n => n != (s.rip - base).toNat) (bne_iff_ne.mpr apart)]
      exact ih (fun h => notMember (List.mem_cons_of_mem _ h))
  simpa only using congrArg (fun sites : List Nat => match sites with
    | [] => none
    | _ :: tail => dec (liveBytes s.mem s.rip (tail.head?.getD code.bytes.length - (s.rip - base).toNat))) eq

abbrev insertDecode := Quic.RangeInsert.X86_64.decode
abbrev removeDecode := Quic.RangeRemove.X86_64.decode

theorem exactSlice {code : Linked.Code} {dec : List UInt8 → Option Instr}
    (cert : ∀ i : Fin code.starts.length,
      let off := code.starts[i]
      let n := code.starts[i.val+1]?.getD code.bytes.length - off
      off < 2^64 ∧ code.starts.dropWhile (· != off) = off :: code.starts.drop (i.val+1) ∧
      (code.starts.drop (i.val+1)).head?.getD code.bytes.length - off = n ∧
        off + n ≤ code.bytes.length ∧ dec ((code.bytes.drop off).take n) = dec (code.bytes.drop off))
    {base : Word} {s : Cpu} {off : Nat} (atSite : off ∈ code.starts) (pc : s.rip = addr base off)
    (img : HasImage s.mem base code.bytes) :
    fetchLeafAt base code dec s = dec (code.bytes.drop off) := by
  obtain ⟨i, hi, atOff⟩ := List.getElem_of_mem atSite
  have checked := cert ⟨i, hi⟩
  let n := code.starts[i+1]?.getD code.bytes.length - code.starts[i]
  change code.starts[i] < 2^64 ∧
    code.starts.dropWhile (· != code.starts[i]) = code.starts[i] :: code.starts.drop (i+1) ∧
    (code.starts.drop (i+1)).head?.getD code.bytes.length - code.starts[i] = n ∧
    code.starts[i] + n ≤ code.bytes.length ∧ dec ((code.bytes.drop code.starts[i]).take n) =
      dec (code.bytes.drop code.starts[i]) at checked
  obtain ⟨bound, site, size, extent, eq⟩ := checked
  rw [atOff] at bound site size extent eq
  rw [leafAddressFound base code s pc bound ⟨_, site, size⟩ extent img dec, eq]

theorem insertSlice {base : Word} {s : Cpu} {off : Nat}
    (atSite : off ∈ Linked.insertX86.starts) (pc : s.rip = addr base off)
    (img : HasImage s.mem base Linked.insertX86.bytes) :
    fetchLeafAt base Linked.insertX86 insertDecode s =
      insertDecode (Linked.insertX86.bytes.drop off) :=
  exactSlice (by decide +kernel) atSite pc img

theorem removeSlice {base : Word} {s : Cpu} {off : Nat}
    (atSite : off ∈ Linked.removeX86.starts) (pc : s.rip = addr base off)
    (img : HasImage s.mem base Linked.removeX86.bytes) :
    fetchLeafAt base Linked.removeX86 removeDecode s =
      removeDecode (Linked.removeX86.bytes.drop off) :=
  exactSlice (by decide +kernel) atSite pc img

def receiverRegion {os : OS} (l : Load os.profile) : Region :=
  ⟨l.actualEntry, Linked.recvX86.bytes.length⟩

def insertRegion {os : OS} (l : Load os.profile) : Region :=
  ⟨Linked.insertEntry l, Linked.insertX86.bytes.length⟩

def removeRegion {os : OS} (l : Load os.profile) : Region :=
  ⟨Linked.removeEntry l, Linked.removeX86.bytes.length⟩

theorem x86CodeRegions {os : OS} (l : Load os.profile) :
    codeRegions l = [receiverRegion l, insertRegion l, removeRegion l] := by cases os <;> rfl

theorem codeApart {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    List.Pairwise Region.Disjoint (callerRegion l :: codeRegions l) :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
    (List.pairwise_cons.mp loaded.geom.separate).2).2).2).2

theorem recvOutside {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} {r : Region} (inside : r.Contains s.rip)
    (apart : (receiverRegion l).Disjoint r) : fetchReceiver l.actualEntry s = none := by
  apply receiverFetchApart
  intro i mem same
  have bound : ∀ j : Fin Linked.recvX86.starts.length,
      Linked.recvX86.starts[j] < Linked.recvX86.bytes.length := by decide +kernel
  obtain ⟨j, h, eq⟩ := List.getElem_of_mem mem
  exact apart _ (receiverContains loaded (by rw [← eq]; exact bound ⟨j, h⟩)) (same ▸ inside)

theorem leafPC {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {r : Region} (member : r ∈ codeRegions l) {i : Nat} (fit : i < r.size) :
    r.Contains (addr r.base i) ∧ addr r.base i ≠ retPC l := by
  have present := regionAt (loaded.geom.valid _ (by simp [member])) fit
  have apart := (List.pairwise_cons.mp (codeApart loaded)).1 _ member
  exact ⟨present, fun same => apart _ loaded.geom.continuation (same ▸ present)⟩

theorem insertBelow {i : Nat} (atSite : i ∈ Linked.insertX86.starts) :
    i < Linked.insertX86.bytes.length := by
  obtain ⟨j, h, rfl⟩ := List.getElem_of_mem atSite
  have bound : ∀ k : Fin Linked.insertX86.starts.length,
    Linked.insertX86.starts[k] < Linked.insertX86.bytes.length := by decide +kernel +revert
  exact bound ⟨j, h⟩

theorem removeBelow {i : Nat} (atSite : i ∈ Linked.removeX86.starts) :
    i < Linked.removeX86.bytes.length := by
  obtain ⟨j, h, rfl⟩ := List.getElem_of_mem atSite
  have bound : ∀ k : Fin Linked.removeX86.starts.length,
    Linked.removeX86.starts[k] < Linked.removeX86.bytes.length := by decide +kernel +revert
  exact bound ⟨j, h⟩

theorem insertFetched {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} {i : Nat} (atSite : i ∈ Linked.insertX86.starts) (pc : s.rip = addr (Linked.insertEntry l) i)
    (img : HasImage s.mem (Linked.insertEntry l) Linked.insertX86.bytes) {inst : Instr}
    (decode : insertDecode (Linked.insertX86.bytes.drop i) = some inst) :
    fetch l s = some inst ∧ s.rip ≠ retPC l := by
  have pair := codeApart loaded
  rw [x86CodeRegions] at pair
  have apart := (List.pairwise_cons.mp (List.pairwise_cons.mp pair).2).1
    (insertRegion l) (by simp)
  have wherePC := leafPC loaded (r := insertRegion l) (by simp [x86CodeRegions]) (insertBelow atSite)
  have nothing := recvOutside loaded (pc.symm ▸ wherePC.1) apart
  refine ⟨?_, pc.symm ▸ wherePC.2⟩
  have e : Linked.insertCode os.profile = Linked.insertX86 := by cases os <;> rfl
  unfold fetch
  rw [nothing, e, Option.orElse_none, insertSlice atSite pc img, decode]
  rfl

theorem removeFetched {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} {i : Nat} (atSite : i ∈ Linked.removeX86.starts) (pc : s.rip = addr (Linked.removeEntry l) i)
    (img : HasImage s.mem (Linked.removeEntry l) Linked.removeX86.bytes) {inst : Instr}
    (decode : removeDecode (Linked.removeX86.bytes.drop i) = some inst) :
    fetch l s = some inst ∧ s.rip ≠ retPC l := by
  have pair := codeApart loaded
  rw [x86CodeRegions] at pair
  have rest := (List.pairwise_cons.mp pair).2
  have apart := (List.pairwise_cons.mp rest).1 (removeRegion l) (by simp)
  have apartInsert := (List.pairwise_cons.mp (List.pairwise_cons.mp rest).2).1 (removeRegion l) (by simp)
  have h := leafPC loaded (r := removeRegion l) (by simp [x86CodeRegions]) (removeBelow atSite)
  have inside : (removeRegion l).Contains s.rip := pc.symm ▸ h.1
  have nothing := recvOutside loaded inside apart
  have noInsert : fetchLeafAt (Linked.insertEntry l) Linked.insertX86 insertDecode s = none := by
    apply noLeafFetch
    intro j site same
    have jh := leafPC loaded (r := insertRegion l) (by simp [x86CodeRegions]) (insertBelow site)
    exact apartInsert _ jh.1 (same ▸ inside)
  refine ⟨?_, pc.symm ▸ h.2⟩
  have e : Linked.insertCode os.profile = Linked.insertX86 := by cases os <;> rfl
  have f : Linked.removeCode os.profile = Linked.removeX86 := by cases os <;> rfl
  unfold fetch
  rw [nothing, e, f, Option.orElse_none, noInsert, Option.orElse_none, removeSlice atSite pc img, decode]

end Quic.RecvPN.X86_64
