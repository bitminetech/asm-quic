import Proofs.QuicHeapAllocARM64Oversize
import Proofs.QuicHeapAllocARM64Scan

namespace Quic.HeapAlloc.ARM64
open Arm64 Registered Quic.Baseline
open Quic.Put24.Contract (Load Profile)

private theorem request_exists (n top : Nat) (minimum : minimumOrder ≤ top) (max : top < 64)
    (fits : n + 16 ≤ blockBytes top) : ∃ want ≤ top, requestedOrder n = some want := by
  have req : requestedOrder n ≠ none := by
    intro absent
    have no := List.find?_eq_none.mp absent top (mem_orders.mpr ⟨minimum, max⟩)
    exact no (decide_eq_true fits)
  cases pick : requestedOrder n with
  | none => contradiction
  | some want =>
    refine ⟨want, ?_, rfl⟩
    by_cases above : want ≤ top
    · exact above
    exfalso
    have short := (request_some pick).2.2.2 top minimum (by omega)
    exact (Nat.not_lt_of_ge fits) short

def orderInit (base : Word) (s : State) : State :=
  (putReg (putReg (putReg s 1 (reg s 1+16)) 9 6) 10 64).setPC (pcAt base 8)

private theorem order_init (base : Word) (s : State) (image : HasImage base s.mem)
    (live : s.status = .Running) (pc : s.pc = pcAt base 5) :
    Steps base [plain base 5, plain base 6, plain base 7] s (orderInit base s) := by
  let a := (putReg s 1 (reg s 1 + 16)).advancePC
  let b := (putReg a 9 6).advancePC
  have aPC : a.pc = pcAt base 6 := by
    change s.pc + 4#64 = _
    rw [pc]
    exact pc_plus base 5 1
  have bPC : b.pc = pcAt base 7 := by
    change a.pc + 4#64 = _
    rw [aPC]
    exact pc_plus base 6 1
  have c : run base 7 b = orderInit base s := by
    rw [effect7]
    have next : (putReg b 10 64).advancePC = (putReg b 10 64).setPC (pcAt base 8) := by
      unfold State.advancePC
      rw [show (putReg b 10 64).pc = b.pc from rfl, bPC]
      exact congrArg (State.setPC (putReg b 10 64)) (pc_plus base 7 1)
    exact next
  exact steps_append (one ⟨5, by decide⟩ image live pc (effect5 base s)) <|
    steps_append (one (s := a) ⟨6, by decide⟩ image live aPC (effect6 base a))
      (one (s := b) ⟨7, by decide⟩ image live bPC c)

def scanInit (base : Word) (s : State) : State :=
  (putReg (putReg (putReg s 11 (reg s 9)) 12 (reg s 0 + 968)) 13 (-1)).setPC (pcAt base 16)

private theorem scan_init (base : Word) (s : State) (image : HasImage base s.mem)
    (live : s.status = .Running) (pc : s.pc = pcAt base 13) :
    Steps base [plain base 13, plain base 14, plain base 15] s (scanInit base s) := by
  let a := (putReg s 11 (reg s 9)).advancePC
  let b := (putReg a 12 (reg s 0 + 968)).advancePC
  have aPC : a.pc = pcAt base 14 := by
    change s.pc + 4#64 = _
    rw [pc]
    exact pc_plus base 13 1
  have bPC : b.pc = pcAt base 15 := by
    change a.pc + 4#64 = _
    rw [aPC]
    exact pc_plus base 14 1
  have bEval : run base 14 a = b := by
    rw [effect14, show reg a 0 = reg s 0 from putReg_other s 11 0 _ (by decide)]
  have cEval : run base 15 b = scanInit base s := by
    rw [effect15]
    have next : (putReg b 13 (-1)).advancePC = (putReg b 13 (-1)).setPC (pcAt base 16) := by
      unfold State.advancePC
      rw [show (putReg b 13 (-1)).pc = b.pc from rfl, bPC]
      exact congrArg (State.setPC (putReg b 13 (-1))) (pc_plus base 15 1)
    exact next
  exact steps_append (one ⟨13, by decide⟩ image live pc (effect13 base s)) <|
    steps_append (one (s := a) ⟨14, by decide⟩ image live aPC bEval)
      (one (s := b) ⟨15, by decide⟩ image live bPC cEval)

set_option maxHeartbeats 1200000 in
theorem entry_request_regular {profile : Profile} {load : Load profile} {a : Invocation}
    (e : LoadedEntry load a) :
    let p := buffers load.actualEntry a
    ∀ h : Heap (stateBytes (bytes a.initial.mem) p) p.extent,
    requestWord (bytes a.initial.mem) p + 16 ≤ blockBytes h.top →
    ∃ want ≤ h.top, requestedOrder (requestWord (bytes a.initial.mem) p) = some want ∧
      ∃ s, Steps p.entry (entryTrace p ++
        [plain p.entry 5, plain p.entry 6, plain p.entry 7] ++
        orderTrace p.entry (want - 6) ++
        [plain p.entry 13, plain p.entry 14, plain p.entry 15]) a.initial s ∧
      ScanHead p a.initial.mem s h.top want ∧ reg s 11 = BitVec.ofNat 64 want ∧
      reg s 0 = p.state ∧ reg s 2 = p.payload ∧ reg s 30 = p.continuation ∧
      s.sp = a.initial.sp ∧ s.vregs = a.initial.vregs ∧
      (∀ r : BitVec 5, 18 ≤ r.toNat → reg s r = reg a.initial r) ∧
      s.regs.read 31 = a.initial.regs.read 31 := by
  dsimp only
  intro h fits
  let p := buffers load.actualEntry a
  let m := a.initial.mem
  let n := requestWord (bytes m) p
  let s := entryState a p
  let started := orderInit p.entry s
  obtain ⟨want, wantLe, wanted⟩ := request_exists n h.top h.minimum h.maximum fits
  obtain ⟨lo, max, enough, smaller⟩ := request_some wanted
  have ⟨sizeWord, requestedWord⟩ := input_words e h
  have sizeLower := block_min h.minimum
  have passed : ¬ (m.read64 (p.state+952) - 16#64).toNat < (m.read64 p.requested).toNat := by
    have lower : 16#64 ≤ m.read64 (p.state + 952) := by
      rw [BitVec.le_def, sizeWord]
      exact Nat.le_trans (by decide : 16 ≤ 64) sizeLower
    rw [BitVec.toNat_sub_of_le lower, sizeWord, requestedWord]
    change ¬ blockBytes h.top - 16 < n
    change n + 16 ≤ blockBytes h.top at fits
    omega
  have goodBranch : s.pc = pcAt p.entry 5 := by
    change (if (m.read64 (p.state+952) - 16#64).toNat < (m.read64 p.requested).toNat
      then pcAt p.entry 54 else pcAt p.entry 5) = _
    rw [if_neg passed]
  have r1 : reg s 1 = m.read64 p.requested := by
    change reg (putReg (putReg (putReg a.initial 8 _) 1 _) 9 _) 1 = _
    rw [putReg_other _ _ _ _ (by decide), putReg_same _ _ _ (by decide)]
  have r8 : reg s 8 = m.read64 (p.state + 952) := by
    change reg (putReg (putReg (putReg a.initial 8 _) 1 _) 9 _) 8 = _
    rw [putReg_other _ _ _ _ (by decide), putReg_other _ _ _ _ (by decide), putReg_same _ _ _ (by decide)]
  have rOther (r : BitVec 5) (o8 : r ≠ 8) (o1 : r ≠ 1) (o9 : r ≠ 9) : reg s r = reg a.initial r := by
    change reg (putReg (putReg (putReg a.initial 8 _) 1 _) 9 _) r = _
    rw [putReg_other _ _ _ _ o9, putReg_other _ _ _ _ o1, putReg_other _ _ _ _ o8]
  have start1 : (reg started 1).toNat = n + 16 := by
    change (reg (putReg (putReg (putReg s 1 _) 9 _) 10 _) 1).toNat = _
    rw [putReg_other _ _ _ _ (by decide), putReg_other _ _ _ _ (by decide), putReg_same _ _ _ (by decide), r1]
    rw [BitVec.toNat_add, requestedWord]
    change (n + 16) % 2^64 = n + 16
    apply Nat.mod_eq_of_lt
    have limit := block_max h.maximum
    change n + 16 ≤ blockBytes h.top at fits
    omega
  have start9 : reg started 9 = BitVec.ofNat 64 6 := by
    change reg (putReg (putReg _ 9 _) 10 _) 9 = _
    rw [putReg_other _ _ _ _ (by decide), putReg_same _ _ _ (by decide)]
    rfl
  have start10 : reg started 10 = BitVec.ofNat 64 (blockBytes 6) :=
    putReg_same _ _ _ (by decide)
  have easy := order_init p.entry s e.image e.live goodBranch
  have orderRun := order_find p.entry started 6 want e.image e.live rfl start9 start10 lo max
      (by rw [start1]; exact enough) (fun j low small => by rw [start1]; exact smaller j low small)
  obtain ⟨u, orderRun, framed, uPC, u9, u10⟩ := orderRun
  let scanState := scanInit p.entry u
  have entryRun := prefix_steps e
  have toScan := scan_init p.entry u (by rw [framed.1]; exact e.image)
    (by rw [framed.2.1]; exact e.live) uPC
  have scanRun := steps_append (steps_append (steps_append entryRun easy) orderRun) toScan
  have sOther (r : BitVec 5) (o1 : r ≠ 1) (o9 : r ≠ 9) (o10 : r ≠ 10) : reg u r = reg s r := by
    rw [framed.2.2.2.2.1 r o9 o10]
    change reg (putReg (putReg (putReg s 1 _) 9 _) 10 _) r = _
    rw [putReg_other _ _ _ _ o10, putReg_other _ _ _ _ o9, putReg_other _ _ _ _ o1]
  have eOther (r : BitVec 5) (o11 : r ≠ 11) (o12 : r ≠ 12) (o13 : r ≠ 13) : reg scanState r = reg u r := by
    change reg (putReg (putReg (putReg u 11 _) 12 _) 13 _) r = _
    rw [putReg_other _ _ _ _ o13, putReg_other _ _ _ _ o12, putReg_other _ _ _ _ o11]
  have e0 : reg scanState 0 = p.state :=
    (eOther 0 (by decide) (by decide) (by decide)).trans
      ((sOther 0 (by decide) (by decide) (by decide)).trans (rOther 0 (by decide) (by decide) (by decide)))
  have e2 : reg scanState 2 = p.payload :=
    (eOther 2 (by decide) (by decide) (by decide)).trans
      ((sOther 2 (by decide) (by decide) (by decide)).trans (rOther 2 (by decide) (by decide) (by decide)))
  have e30 : reg scanState 30 = p.continuation :=
    (eOther 30 (by decide) (by decide) (by decide)).trans
      ((sOther 30 (by decide) (by decide) (by decide)).trans (rOther 30 (by decide) (by decide) (by decide)))
  have e8 : reg scanState 8 = BitVec.ofNat 64 (blockBytes h.top) := by
    rw [eOther 8 (by decide) (by decide) (by decide), sOther 8 (by decide) (by decide) (by decide), r8,
      ← sizeWord, BitVec.ofNat_toNat]
    simp [m, p]
  have e11 : reg scanState 11 = BitVec.ofNat 64 want := by
    change reg (putReg (putReg (putReg u 11 _) 12 _) 13 _) 11 = _
    rw [putReg_other _ _ _ _ (by decide), putReg_other _ _ _ _ (by decide), putReg_same _ _ _ (by decide), u9]
  have e12 : reg scanState 12 = p.state + 968 := by
    change reg (putReg (putReg (putReg u 11 _) 12 _) 13 _) 12 = _
    rw [putReg_other _ _ _ _ (by decide), putReg_same _ _ _ (by decide)]
    rw [← eOther 0 (by decide) (by decide) (by decide), e0]
  have e13 : reg scanState 13 = BitVec.ofNat 64 noBlock := putReg_same _ _ _ (by decide)
  refine ⟨want, wantLe, wanted, scanState, scanRun,
    ⟨rfl, framed.2.1.trans e.live, by rw [show scanState.mem = m from framed.1]; exact e.image,
      framed.1, e12, (eOther 9 (by decide) (by decide) (by decide)).trans u9,
      (eOther 10 (by decide) (by decide) (by decide)).trans u10, e8, e13⟩, e11, e0, e2, e30, framed.2.2.1, framed.2.2.2.1, ?_, framed.2.2.2.2.2⟩
  intro r high
  have distinct (j : BitVec 5) (low : j.toNat < 18) : r ≠ j := by
    intro eq
    subst r
    omega
  exact (eOther r (distinct 11 (by decide)) (distinct 12 (by decide)) (distinct 13 (by decide))).trans
    ((sOther r (distinct 1 (by decide)) (distinct 9 (by decide)) (distinct 10 (by decide))).trans
      (rOther r (distinct 8 (by decide)) (distinct 1 (by decide)) (distinct 9 (by decide))))

def scanTo (p : Buffers) (want order : Nat) : List Event :=
  scanEvents p want (order - want) ++ scanPrefix p.entry (p.state + BitVec.ofNat 64 (headField order))

set_option maxHeartbeats 1500000 in
theorem find_head {p : Buffers} {m : Memory} {s : State}
    (heap : Heap (stateBytes (bytes m) p) p.extent) {n want : Nat}
    (request : requestedOrder n = some want) (bound : want ≤ heap.top)
    (head : ScanHead p m s heap.top want) (leases : Leases p image.length 0)
    (canRead : ∀ v w, inside p.stateRegion v w → m.canRead v w = true)
    (choice : Option (Nat × Nat × Nat))
    (picked : select (stateBytes (bytes m) p) (blockBytes heap.top) n = choice) :
    match choice with
    | none =>
      ∃ t, Steps p.entry (scanTo p want heap.top ++ [plain p.entry 19, plain p.entry 20]) s t ∧
        t.pc = pcAt p.entry 54 ∧ ScanFrame s t
    | some (_, order, offset) =>
      ∃ t, Steps p.entry (scanTo p want order) s t ∧ t.pc = pcAt p.entry 24 ∧
        ScanFrame s t ∧ reg t 9 = BitVec.ofNat 64 order ∧
        reg t 10 = BitVec.ofNat 64 (blockBytes order) ∧ reg t 14 = BitVec.ofNat 64 offset := by
  let mem := stateBytes (bytes m) p
  have backing : fixedBytes ≤ p.extent := by have lim := heap.containsHeap; omega
  have permissions (k : Nat) (valid : k ≤ heap.top) :
      m.canRead (p.state + BitVec.ofNat 64 (headField k)) 8 = true := by
    apply canRead
    exact stateFits leases (Nat.le_trans (head_fits (by have max := heap.maximum; omega : k < 64)) backing) (by decide)
  have words (k : Nat) (valid : k ≤ heap.top) : m.read64 (p.state + BitVec.ofNat 64 (headField k)) =
      BitVec.ofNat 64 (readLE mem (headField k) 8) := by
    have known := state_word m p (leases.valid p.stateRegion (by simp))
      (Nat.le_trans (head_fits (by have max := heap.maximum; omega : k < 64)) backing)
    change readLE mem (headField k) 8 = _ at known
    rw [known]
    simp
  have approach (k : Nat) (lo : want ≤ k) (hi : k ≤ heap.top)
      (empty : ∀ j, want ≤ j → j < k → readLE mem (headField j) 8 = noBlock) :
      ∃ t, Steps p.entry (scanEvents p want (k - want)) s t ∧
        ScanHead p m t heap.top k ∧ ScanFrame s t := by
    obtain ⟨t, run, fresh, frame⟩ := scan_skip head (k-want) (by omega) heap.maximum
      (fun j _ hij => permissions j (by omega)) (fun j wj jbound => by
        rw [words j (by omega), empty j wj (by omega)])
    refine ⟨t, run, ?_, frame⟩
    rwa [show want + (k-want) = k by omega] at fresh
  cases choice with
  | none =>
    have empty := selection_none_heads request heap.maximum picked
    obtain ⟨u, run, new, frame⟩ := approach heap.top bound (by omega)
      (fun j lo hi => empty j lo (by omega))
    let v := (examined u).setPC (pcAt p.entry 19)
    have known : u.mem.read64 (headPtr u) = reg u 13 := by
      rw [scan_ptr new, new.bytes, new.none, words heap.top (by omega), empty heap.top bound (by omega)]
    have peek := scan_load p.entry u new.image new.live new.pc
      (by rw [scan_ptr new, new.bytes]; exact permissions _ (by omega))
    dsimp only at peek
    simp only [known, ne_self_iff_false, if_false] at peek
    rw [scan_ptr new] at peek
    have eq : reg v 10 = reg v 8 := by
      change reg (putReg u 14 _) 10 = reg (putReg u 14 _) 8
      rw [putReg_other _ _ _ _ (by decide), putReg_other _ _ _ _ (by decide), new.size, new.limit]
    have last := scan_exhausted p.entry v new.image new.live rfl eq
    have all := steps_append (steps_append run peek) last
    refine ⟨scanStop p.entry v, all, rfl, scan_frame_trans frame ⟨rfl,rfl,rfl,rfl,?_,rfl⟩⟩
    intro r _ _ r14
    exact putReg_other _ _ _ _ r14
  | some result =>
    obtain ⟨w, k, offset⟩ := result
    obtain ⟨req, lo, hi, _, eq, live⟩ := selection_bounds picked
    have wantEq : w = want := Option.some.inj (req.symm.trans request)
    subst w
    obtain ⟨u, run, new, frame⟩ := approach k lo hi (selection_minimal picked)
    let v := (examined u).setPC (pcAt p.entry 24)
    have read : u.mem.read64 (headPtr u) = BitVec.ofNat 64 offset := by
      rw [scan_ptr new, new.bytes, words k hi, eq]
    have notEmpty : u.mem.read64 (headPtr u) ≠ reg u 13 := by
      rw [read, new.none]
      exact fun same => live (by
        have nat := congrArg BitVec.toNat same
        have large : offset < 2^64 := by
          rw [eq]
          have r := state_word m p (leases.valid p.stateRegion (by simp))
            (Nat.le_trans (head_fits (by have max := heap.maximum; omega : k < 64)) backing)
          change readLE mem (headField k) 8 = _ at r
          rw [r]
          exact BitVec.isLt _
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt large, noBlock] using nat)
    have peek := scan_load p.entry u new.image new.live new.pc
      (by rw [scan_ptr new, new.bytes]; exact permissions _ hi)
    dsimp only at peek
    simp only [if_pos notEmpty] at peek
    rw [scan_ptr new] at peek
    refine ⟨v, steps_append run peek, rfl, scan_frame_trans frame ⟨rfl,rfl,rfl,rfl,?_,rfl⟩,
      (putReg_other u 14 9 _ (by decide)).trans new.index,
      (putReg_other u 14 10 _ (by decide)).trans new.size,
      (putReg_same u 14 _ (by decide)).trans read⟩
    intro r _ _ r14
    exact putReg_other _ _ _ _ r14

end Quic.HeapAlloc.ARM64
