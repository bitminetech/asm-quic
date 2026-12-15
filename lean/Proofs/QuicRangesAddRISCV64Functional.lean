import Proofs.QuicRangesAddRISCV64Overlap
import Proofs.QuicRangesAddRISCV64Loss
import Proofs.QuicRangesAddRISCV64Insert

noncomputable section

namespace Quic.RangesAdd.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Obs Chain)

attribute [local irreducible] bytes listBytes

def initTrace (load : Load .linuxRV) : List Obs :=
  [siteObs load 32 4, siteObs load 36 4, siteObs load 40 2]

def scanSelectedTrace (load : Load .linuxRV) (c : Invocation) (i : Nat) : List Obs :=
  scanPrefixTrace load c 0 i ++
    if i = activeCount c then scanTestTrace load c i true
    else scanTestTrace load c i false ++
      [siteObs load 58 4 [⟨.read, slotPtr c i, 8⟩], siteObs load 62 4]

set_option maxHeartbeats 4000000 in
theorem scan_selected (load : Load .linuxRV) (c : Invocation) (s : RAMMachine)
    (input : Entered registered load c) (valid : validRequest c)
    (validated : Validated load c s) (front rest : List Interval)
    (split : active (bytes c c.state) c.list.toNat = front ++ rest)
    (earlier : ∀ r ∈ front, r.stop < (incoming c).start)
    (next : ∀ r, rest.head? = some r → (incoming c).start ≤ r.stop) :
    let i := front.length
    ∃ t, Chain (transition load) s (initTrace load ++ scanSelectedTrace load c i) t ∧
      ScanSelected load c t i (if i = activeCount c ∨ (incoming c).stop < (row c i).start then 110 else 66) ∧
      (i < activeCount c → ScratchGPR.get t .a7 = some (row c i).start ∧
        ScratchGPR.get t .t0 = some (row c i).stop) := by
  dsimp only
  let i := front.length
  have len : (active (bytes c c.state) c.list.toNat).length = activeCount c := active_length _ _
  rw [split, List.length_append] at len
  have bound : i ≤ activeCount c := by dsimp only [i]; omega
  obtain ⟨u, init, uRegs⟩ := initialize_scan load c s input validated
  have prefixRows (j : Nat) (hj : j < i) : (row c j).stop.toNat < (requestWord c 0).toNat := by
    have h := active_pick c j (by omega)
    rw [split, List.getElem?_append_left hj] at h
    have x := earlier (row c j) (List.mem_of_getElem? h)
    rw [BitVec.lt_def] at x
    exact x
  obtain ⟨v, prefixChain, vRegs⟩ := scan_prefix load c 0 i u input valid (by omega) uRegs
    (fun j _ hj => prefixRows j (by omega))
  rw [Nat.zero_add] at vRegs
  have clean : ScanRegisters load c v i := vRegs
  by_cases ending : i = activeCount c
  · have atEnd : ScanRegisters load c v (activeCount c) := by rw [← ending]; exact clean
    obtain ⟨t, check, out⟩ := scan_end load c v input atEnd
    have q : front.length = activeCount c := ending
    have pcEq : (if front.length = activeCount c ∨ (incoming c).stop < (row c front.length).start then 110 else 66) = 110 :=
      if_pos (.inl q)
    rw [pcEq]
    refine ⟨t, ?_, ?_, fun impossible => (by omega : False).elim⟩
    · unfold scanSelectedTrace
      rw [if_pos q]
      have check' : Chain (transition load) v (scanTestTrace load c front.length true) t := q.symm ▸ check
      exact chain_join init (chain_join prefixChain check')
    · exact q.symm ▸ out
  · have inside : i < activeCount c := by omega
    have rowsRemain : 0 < rest.length := by dsimp only [i] at inside; omega
    have selected := active_pick_append c front rest split 0 rowsRemain
    have selectedHead : rest.head? = some (row c i) := by
      simpa only [List.head?_eq_getElem?, Nat.add_zero] using selected
    have canMeet : (requestWord c 0).toNat ≤ (row c i).stop.toNat := by
      have h := next (row c i) selectedHead
      rw [BitVec.le_def] at h
      exact h
    obtain ⟨w, probe, wRegs, wStop⟩ := scan_test load c v i input valid inside clean
    rw [if_pos canMeet] at wRegs
    obtain ⟨t, classify, tRegs, tStart, tStop⟩ := classify_gap load c w i input valid inside wRegs
    have offEq : (if front.length = activeCount c ∨ (incoming c).stop < (row c front.length).start then 110 else 66) =
        (if (requestWord c 8).toNat < (row c i).start.toNat then 110 else 66) := by
      change (if i = activeCount c ∨ (requestWord c 8).toNat < (row c i).start.toNat then 110 else 66) = _
      simp only [ending, false_or]
    rw [offEq]
    refine ⟨t, ?_, tRegs, fun _ => ⟨tStart, tStop.trans wStop⟩⟩
    unfold scanSelectedTrace
    have ne : front.length ≠ activeCount c := ending
    rw [if_neg ne]
    exact chain_join init (chain_join prefixChain (chain_join probe classify))

open Classical in
def canonicalTrace (load : Load .linuxRV) (c : Invocation) : List Obs :=
  if validRequest c then
    let splice := exactSplice (active (bytes c c.state) c.list.toNat) (incoming c)
    validateTrace load c ++ (initTrace load ++ scanSelectedTrace load c splice.first) ++
      if splice.first < splice.past then overlapTrace load c splice.first splice.past
      else if activeCount c < (requestWord c 16).toNat then insertTrace load c splice.first
      else if requestWord c 16 = 4 then lossTrace load c splice.first else rejectAckTrace load
  else invalidTrace load c

theorem invalid_reference (c : Invocation) (invalid : ¬ validRequest c) :
    reference (bytes c c.state) c.list.toNat c.request.toNat = (2, bytes c c.state) := by
  unfold reference plan
  let count := activeCount c
  let cap := (requestWord c 16).toNat
  have rows : (active (bytes c c.state) c.list.toNat).length = count := active_length _ _
  have bad : (cap ≠ 4 ∧ cap ≠ 6) ∨ cap < (active (bytes c c.state) c.list.toNat).length ∨
      (incoming c).stop < (incoming c).start := by
    by_cases supported : cap = 4 ∨ cap = 6
    · by_cases fits : cap < count
      · right
        left
        rw [rows]
        exact fits
      · right
        right
        by_cases reversed : (incoming c).stop < (incoming c).start
        · exact reversed
        · exact (invalid ⟨supported, Nat.le_of_not_gt fits, Nat.le_of_not_gt reversed⟩).elim
    · exact .inl ⟨fun h => supported (.inl h), fun h => supported (.inr h)⟩
  have rejected : ((requestAt (bytes c c.state) c.request.toNat).capacity ≠ 4 ∧
      (requestAt (bytes c c.state) c.request.toNat).capacity ≠ 6) ∨
      (requestAt (bytes c c.state) c.request.toNat).capacity < (active (bytes c c.state) c.list.toNat).length ∨
      (requestAt (bytes c c.state) c.request.toNat).incoming.stop <
        (requestAt (bytes c c.state) c.request.toNat).incoming.start := bad
  rw [if_pos rejected]


set_option maxHeartbeats 6000000 in
theorem registered_tracked (load : Load .linuxRV) (c : Invocation) (input : Entered registered load c) :
    ∃ t, Runs registered load c (canonicalTrace load c) t ∧ registered.complete load c t ∧
      TrackedABI load c t ∧ (t.regs.get? .x10).isSome ∧
      (UInt64.ofBitVec (registered.status t), bytes c t) = reference (bytes c c.state) c.list.toNat c.request.toNat := by
  have validation := validate_request load c input
  by_cases valid : validRequest c
  · obtain ⟨u, validated, _, uRegs⟩ := validation.1 valid
    have ordered : wellFormed (active (bytes c c.state) c.list.toNat) := input.2.activeOrder valid.1 valid.2.1
    obtain ⟨front, middle, rest, split, splice, earlier, touching, next, after⟩ :=
      exactSplice_window (active (bytes c c.state) c.list.toNat) (incoming c) ordered
    let i := front.length
    have rejoined : active (bytes c c.state) c.list.toNat = front ++ (middle ++ rest) := by
      rw [← List.append_assoc]
      exact split
    have len : (active (bytes c c.state) c.list.toNat).length = activeCount c := active_length _ _
    rw [split, List.length_append, List.length_append] at len
    have indexBound : i ≤ activeCount c := by dsimp only [i]; omega
    obtain ⟨v, scan, vRegs, endpoints⟩ := scan_selected load c u input valid uRegs front (middle ++ rest)
      rejoined earlier next
    have prefixChain := chain_join validated scan
    rw [canonicalTrace, if_pos valid]
    dsimp only
    rw [splice]
    dsimp only
    cases middle with
    | nil =>
      have gap : ∀ r, rest.head? = some r → ¬ r.stop < requestWord c 0 ∧ requestWord c 8 < r.start := by
        intro r h
        have low : (requestWord c 0).toNat ≤ r.stop.toNat := next r (by simpa only [List.nil_append] using h)
        have high : requestWord c 8 < r.start := after r (List.mem_of_getElem?
          ((List.head?_eq_getElem? (l := rest)).symm.trans h))
        exact ⟨Nat.not_lt_of_ge low, high⟩
      have noOverlap : ¬ front.length < front.length + ([] : List Interval).length := by simp
      rw [if_neg noOverlap]
      have joined : active (bytes c c.state) c.list.toNat = front ++ rest := by
        simpa only [List.append_nil] using split
      have toGap : i = activeCount c ∨ (incoming c).stop < (row c i).start := by
        by_cases ending : i = activeCount c
        · exact .inl ending
        · have restLen : 0 < rest.length := by
            simp only [List.length_nil, Nat.add_zero] at len
            dsimp only [i] at ending indexBound
            omega
          have h := active_pick_append c front rest joined 0 restLen
          rw [Nat.add_zero] at h
          exact .inr (after _ (List.mem_of_getElem? h))
      rw [if_pos toGap] at vRegs
      by_cases room : activeCount c < (requestWord c 16).toNat
      · rw [if_pos room]
        obtain ⟨t, suffix, done, abi, present, out⟩ :=
          insert_complete load c v i input valid vRegs room indexBound front rest joined rfl earlier gap
        exact ⟨t, chain_join prefixChain suffix, done, abi, present, out⟩
      · rw [if_neg room]
        have full : activeCount c = (requestWord c 16).toNat := Nat.le_antisymm valid.2.1 (Nat.le_of_not_gt room)
        rcases valid.1 with cap | cap
        · have capWord : requestWord c 16 = 4 := BitVec.eq_of_toNat_eq cap
          rw [if_pos capWord]
          obtain ⟨t, suffix, done, abi, present, out⟩ := loss_complete load c v i input valid vRegs
            (full.trans cap) capWord (by omega) front rest joined rfl earlier gap
          exact ⟨t, chain_join prefixChain suffix, done, abi, present, out⟩
        · have capWord : requestWord c 16 = 6 := BitVec.eq_of_toNat_eq cap
          rw [if_neg (show requestWord c 16 ≠ 4 by rw [capWord]; decide)]
          obtain ⟨t, suffix, done, abi, present, out⟩ := reject_ack_complete load c v i input valid vRegs
            (full.trans cap) capWord front rest joined earlier gap
          exact ⟨t, chain_join prefixChain suffix, done, abi, present, out⟩
    | cons head suffix =>
      have inside : i < activeCount c := by
        dsimp only [i]
        simp only [List.length_cons] at len
        omega
      obtain ⟨a7, t0⟩ := endpoints inside
      have matched : (row c i).start ≤ (incoming c).stop := by
        have h := active_pick_append c front ((head :: suffix) ++ rest) rejoined 0 (by simp)
        simp only [List.cons_append, List.getElem?_cons_zero, Nat.add_zero, Option.some.injEq] at h
        rw [← h]
        exact touching head (List.mem_cons_self ..)
      have notGap : ¬ (i = activeCount c ∨ (incoming c).stop < (row c i).start) := by
        intro h
        exact h.elim (Nat.ne_of_lt inside) (Nat.not_lt_of_ge matched)
      rw [if_neg notGap] at vRegs
      have overlap : front.length < front.length + (head :: suffix).length := by
        simp only [List.length_cons]
        omega
      rw [if_pos overlap]
      obtain ⟨t, finish, done, abi, present, out⟩ :=
        overlap_complete load c v input valid front head suffix rest split ordered touching after splice vRegs a7 t0
      exact ⟨t, chain_join prefixChain finish, done, abi, present, out⟩
  · rw [canonicalTrace, if_neg valid]
    obtain ⟨t, runs, _, done, abi, status, out⟩ := validation.2 valid
    refine ⟨t, runs, done, abi, status_present status (by decide), ?_⟩
    change bytes c t = bytes c c.state at out
    rw [invalid_reference c valid, status, out]
    rfl

theorem registered_with_status (load : Load .linuxRV) (c : Invocation) (input : Entered registered load c) :
    ∃ t, Runs registered load c (canonicalTrace load c) t ∧ registered.complete load c t ∧
      registered.abi load c t ∧ (t.regs.get? .x10).isSome ∧
      (UInt64.ofBitVec (registered.status t), bytes c t) = reference (bytes c c.state) c.list.toNat c.request.toNat := by
  obtain ⟨t,run,done,abi,present,out⟩ := registered_tracked load c input
  exact ⟨t,run,done,⟨abi.1,abi.2.1⟩,present,out⟩

theorem registered_functional (load : Load .linuxRV) (c : Invocation) (input : Entered registered load c) :
    ∃ t, Runs registered load c (canonicalTrace load c) t ∧ registered.complete load c t ∧
      registered.abi load c t ∧
      (UInt64.ofBitVec (registered.status t), bytes c t) = reference (bytes c c.state) c.list.toNat c.request.toNat := by
  obtain ⟨t, run, done, abi, _, result⟩ := registered_with_status load c input
  exact ⟨t, run, done, abi, result⟩

end Quic.RangesAdd.RISCV64
