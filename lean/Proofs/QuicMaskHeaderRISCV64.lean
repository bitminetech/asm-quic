import Expected.QuicMaskHeaderRISCV64
import Proofs.QuicMaskHeaderRISCV64Decode
import Proofs.RISCV64WordRAM

noncomputable section

namespace Quic.MaskHeader.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Sail.ConcurrencyInterfaceV1.PreSail

private theorem frameInitial (c : Context) : frames c c.initial :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem framePut (c : Context) {s : RAMMachine} (frame : frames c s)
    (r : Register) (v : RegisterType r) (h : modifiedRegister r) :
    frames c (put s r v) := by
  exact ⟨fun q hq => (read_put_other s r q v (fun eq => hq (eq ▸ h))).trans (frame.1 q hq),
    frame.2⟩

private theorem compressedEnabled (c : Context) (h : Entry c) {s : RAMMachine}
    (frame : frames c s) : (currentlyEnabled .Ext_Zca).run s = .ok true s :=
  zca_enabled s ((frame.1 .misa (by simp [modifiedRegister])).trans h.misa)

private theorem noLanding (c : Context) (h : Entry c) {s : RAMMachine}
    (frame : frames c s) : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s :=
  landing_pads_disabled s ((frame.1 .cur_privilege (by simp [modifiedRegister])).trans h.user)
    (user_landing_disabled s ((frame.1 .misa (by simp [modifiedRegister])).trans h.misa)
      ((frame.1 .senvcfg (by simp [modifiedRegister])).trans h.supervisor)
      ((frame.1 .menvcfg (by simp [modifiedRegister])).trans h.machine))

private theorem fetchAt (c : Context) (h : Entry c) {s : RAMMachine}
    (frame : frames c s) (i : Nat) (hi : i ∈ sites) (even : i % 2 = 0)
    (pc : s.regs.get? .PC = some (c.base + BitVec.ofNat 64 i)) :
    (fetch ()).run s = .ok (if isRVC (halfword i) then .F_RVC (halfword i)
      else .F_Base (nextHalf c i ++ halfword i)) s := by
  have alignment : Sail.BitVec.access (c.base + BitVec.ofNat 64 i) 0 = 0#1 := by
    apply halfword_aligned_of_toNat
    have baseEven := h.codeAligned
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact fetch_from_mapping (mapping := c.mapping) _ _ _ pc alignment (compressedEnabled c h frame)
    (initialFetchGranules_to_fetchGranules (h.platform.fetch s frame i hi (h.fetchAt i hi)))

private theorem retireShort {s after : RAMMachine}
    (word : BitVec 16) (instr : instruction) (pc next : Address) (event : Event)
    (atPC : s.regs.get? .PC = some pc)
    (fetched : (fetch ()).run s = .ok (.F_RVC word) s)
    (decoded : (encdec_compressed_backwards word).run s = .ok instr s)
    (observation : (observe pc instr).run s = .ok event s)
    (effect : (executeSite instr).run (put s .nextPC (pc + 2#64)) =
      .ok (.Retire_Success ()) after) (atNext : after.regs.get? .nextPC = some next) :
    retireObserved.run s = .ok (some event) (put after .PC next) := by
  have retired := retire_decoded executeSite 2 instr pc next atPC effect atNext
  have readPC := run_read s .PC pc atPC
  simp only [retireObserved, run_bind, show get_arch_pc () = LeanRV64D.readReg .PC from rfl,
    readPC, fetched, decoded, observation, retired, if_true, run_pure]

private theorem retireLong {s after : RAMMachine}
    (word : BitVec 32) (instr : instruction) (pc next : Address) (event : Event)
    (atPC : s.regs.get? .PC = some pc)
    (fetched : (fetch ()).run s = .ok (.F_Base word) s)
    (decoded : (encdec_backwards word).run s = .ok instr s)
    (observation : (observe pc instr).run s = .ok event s)
    (effect : (executeSite instr).run (put s .nextPC (pc + 4#64)) =
      .ok (.Retire_Success ()) after) (atNext : after.regs.get? .nextPC = some next) :
    retireObserved.run s = .ok (some event) (put after .PC next) := by
  have retired := retire_decoded executeSite 4 instr pc next atPC effect atNext
  have readPC := run_read s .PC pc atPC
  simp only [retireObserved, run_bind, show get_arch_pc () = LeanRV64D.readReg .PC from rfl,
    readPC, fetched, decoded, observation, retired, if_true, run_pure]

def Encoding.width : Encoding → Nat
  | .short _ => 2
  | .long _ => 4

private def matchesSite (site : Nat × Encoding × instruction) : Bool :=
  let (i, code, _) := site
  i % 2 == 0 && match code with
    | .short word => halfword i == word && isRVC word
    | .long word => i + 2 != bytes.length && !isRVC (halfword i) &&
        ((halfword (i + 2) ++ halfword i : BitVec 32) == word)

set_option maxRecDepth 100000 in
private theorem imageMatches : decodedSites.all matchesSite = true := by
  decide +kernel

theorem retireAt (c : Context) (h : Entry c) {s after : RAMMachine}
    (frame : frames c s) (offset : Nat) (code : Encoding) (op : instruction)
    (known : (offset, code, op) ∈ decodedSites)
    (pc : s.regs.get? .PC = some (c.base + BitVec.ofNat 64 offset))
    (event : Event) (observed : (observe (c.base + BitVec.ofNat 64 offset) op).run s = .ok event s)
    (effect : (executeSite op).run
        (put s .nextPC (c.base + BitVec.ofNat 64 offset + BitVec.ofNat 64 code.width)) =
      .ok (.Retire_Success ()) after)
    (next : Address) (atNext : after.regs.get? .nextPC = some next) :
    retireObserved.run s = .ok (some event) (put after .PC next) := by
  have encoding := List.all_eq_true.mp imageMatches (offset, code, op) known
  have even : offset % 2 = 0 := by
    have paired := Bool.and_eq_true_iff.mp encoding
    simpa only [beq_iff_eq] using paired.1
  have grant := fetchAt c h frame offset (List.mem_map_of_mem known) even pc
  have decode := decodedAt s offset code op known (compressedEnabled c h frame) (noLanding c h frame)
  cases code with
  | short word =>
    have shape : halfword offset = word ∧ isRVC word = true := by
      have paired := Bool.and_eq_true_iff.mp encoding
      simpa only [Bool.and_eq_true, beq_iff_eq] using paired.2
    simp only [shape.1, shape.2, if_true] at grant
    exact retireShort word op _ next event pc grant decode observed effect atNext
  | long word =>
    have shape : (offset + 2 ≠ bytes.length ∧ isRVC (halfword offset) = false) ∧
        (halfword (offset + 2) ++ halfword offset : BitVec 32) = word := by
      have paired := Bool.and_eq_true_iff.mp encoding
      simpa only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', beq_iff_eq] using paired.2
    have fetched : (fetch ()).run s = .ok (.F_Base (halfword (offset + 2) ++ halfword offset)) s := by
      simpa only [shape.1.2, Bool.false_eq_true, if_false, nextHalf, if_neg shape.1.1] using grant
    rw [shape.2] at fetched
    exact retireLong word op _ next event pc fetched decode observed effect atNext

/-- Every observed event is justified by an actual successful retirement. -/
inductive FetchedPath : RAMMachine → List Event → RAMMachine → Prop where
  | done (s : RAMMachine) : FetchedPath s [] s
  | step {s t u : RAMMachine} {e : Event} {es : List Event}
      (retired : retireObserved.run s = .ok (some e) t)
      (tail : FetchedPath t es u) : FetchedPath s (e :: es) u

theorem FetchedPath.execute {s t : RAMMachine} {events : List Event}
    (path : FetchedPath s events t) :
    (run events.length).run s = .ok (some events) t := by
  induction path with
  | done s => rfl
  | step retired tail ih => simp only [List.length_cons, run, run_bind, retired, ih, run_pure, Option.map_some]

theorem FetchedPath.append {s t u : RAMMachine} {es fs : List Event}
    (first : FetchedPath s es t) (rest : FetchedPath t fs u) :
    FetchedPath s (es ++ fs) u := by
  induction first with
  | done _ => exact rest
  | step h _ ih => exact .step h (ih rest)

theorem publicTrace_of_contract (semantics : Contract) : PublicTrace := by
  intro c d hc hd publicInputs
  obtain ⟨c', rc, _, nc⟩ := semantics c hc
  obtain ⟨d', rd, _, nd⟩ := semantics d hd
  have p0 := publicInputs.2.1 0
  have p1 := publicInputs.2.1 1
  have p2 := publicInputs.2.1 2
  change c.window = d.window at p0
  change c.width = d.width at p1
  change c.mask = d.mask at p2
  have trace : fixedTrace c = fixedTrace d := by
    unfold fixedTrace
    rw [publicInputs.1, p0, p1, p2]
  exact ⟨c', d', fixedTrace c, rc, trace ▸ rd, nc, nd⟩

private abbrev r : BitVec 5 → regidx := .Regidx

set_option maxHeartbeats 4000000

private theorem inputRead (c : Context) (h : Entry c) {s : RAMMachine}
    (frame : frames c s) (i : Fin 3) (reg : regidx)
    (source : (rX_bits reg).run s = .ok (input c i) s) :
    (vmem_read reg 0 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes c.mapping (input c i) 8)) s := by
  have unm := h.platform.loadAddress s frame i (h.unmasked i)
  have status := (frame.1 .mstatus (by simp [modifiedRegister])).trans h.statusReg
  have user := (frame.1 .cur_privilege (by simp [modifiedRegister])).trans h.user
  have mode := h.platform.mode s frame h.mode
  have access := h.platform.load s frame i (h.read i)
  have al := h.inputsAligned i
  have plusZero : input c i + (0 : Address) = input c i := BitVec.add_zero _
  have got := registerWordRead (mapping := c.mapping) (s := s) (pointer := input c i) (off := 0)
    reg source (by rw [plusZero]; exact unm) c.status c.mode
    status h.mprv user mode (by rw [plusZero]; exact access)
    (by rw [plusZero]; exact al)
  rw [plusZero] at got
  exact got

def advanceWord (s : RAMMachine) (next : Address)
    (reg : Register) (value : RegisterType reg) :=
  put (put (put s .nextPC next) reg value) .PC next

set_option maxHeartbeats 4000000

theorem load10 (c : Context) (h : Entry c) {s : RAMMachine}
    (frame : frames c s)
    (pc : s.regs.get? .PC = some (c.base + 0#64))
    (src : s.regs.get? .x10 = some c.window) :
    retireObserved.run s = .ok (some (c.base + 0#64, some (c.window, 8), none))
      (advanceWord s (c.base + 4#64) .x5 (mappedBytes c.mapping c.window 8)) := by
  let next := c.base + 4#64
  have sequential : c.base + 0#64 + 4#64 = next := by rw [BitVec.add_assoc]; rfl
  let staged := put s .nextPC (c.base + 0#64 + 4#64)
  have stagedFrame := framePut c frame .nextPC (c.base + 0#64 + 4#64) (by simp [modifiedRegister])
  have read (t : RAMMachine) (known : t.regs.get? .x10 = some c.window) :
      (rX_bits (r 10)).run t = .ok c.window t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x10 _ known]
  have source := read staged ((read_put_other s .nextPC .x10 _ (by decide)).trans src)
  have access := inputRead c h stagedFrame 0 (r 10) source
  have checked : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
  have effect : (executeSite (.LOAD (0, r 10, r 5, false, 8))).run staged =
      .ok (.Retire_Success ()) (put staged .x5 (mappedBytes c.mapping c.window 8)) := by
    change (execute_LOAD 0 (r 10) (r 5) false 8).run staged = _
    simp only [execute_LOAD, run_bind, checked]
    erw [access]
    change (wX_bits _ (extend_value false (mappedBytes c.mapping (input c 0) 8)) >>=
      fun _ => pure RETIRE_SUCCESS).run staged = _
    simp only [extend_value, sign_extend, Sail.BitVec.signExtend, BitVec.signExtend_eq]
    rfl
  have observation : (observe (c.base + 0#64) (.LOAD (0, r 10, r 5, false, 8))).run s =
      .ok (c.base + 0#64, some (c.window, 8), none) s := by
    change ((rX_bits (r 10)) >>= fun address => pure (_, some (address, 8), none)).run s = _
    rw [run_bind, read s src]
    rfl
  have known : (0, .long 0x00053283, .LOAD (0, r 10, r 5, false, 8)) ∈ decodedSites := by simp [decodedSites]
  have ret := retireAt c h frame 0 (.long 0x00053283) (.LOAD (0, r 10, r 5, false, 8)) known pc _ observation effect next
    ((read_put_other staged .x5 .nextPC _ (by decide)).trans
      ((read_put s .nextPC _).trans (congrArg some sequential)))
  simpa only [staged, sequential, advanceWord, next] using ret

theorem load11 (c : Context) (h : Entry c) {s : RAMMachine}
    (frame : frames c s)
    (pc : s.regs.get? .PC = some (c.base + 4#64))
    (src : s.regs.get? .x11 = some c.width) :
    retireObserved.run s = .ok (some (c.base + 4#64, some (c.width, 8), none))
      (advanceWord s (c.base + 8#64) .x6 (mappedBytes c.mapping c.width 8)) := by
  let next := c.base + 8#64
  have sequential : c.base + 4#64 + 4#64 = next := by rw [BitVec.add_assoc]; rfl
  let staged := put s .nextPC (c.base + 4#64 + 4#64)
  have stagedFrame := framePut c frame .nextPC (c.base + 4#64 + 4#64) (by simp [modifiedRegister])
  have read (t : RAMMachine) (known : t.regs.get? .x11 = some c.width) :
      (rX_bits (r 11)).run t = .ok c.width t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x11 _ known]
  have source := read staged ((read_put_other s .nextPC .x11 _ (by decide)).trans src)
  have access := inputRead c h stagedFrame 1 (r 11) source
  have checked : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
  have effect : (executeSite (.LOAD (0, r 11, r 6, false, 8))).run staged =
      .ok (.Retire_Success ()) (put staged .x6 (mappedBytes c.mapping c.width 8)) := by
    change (execute_LOAD 0 (r 11) (r 6) false 8).run staged = _
    simp only [execute_LOAD, run_bind, checked]
    erw [access]
    change (wX_bits _ (extend_value false (mappedBytes c.mapping (input c 1) 8)) >>=
      fun _ => pure RETIRE_SUCCESS).run staged = _
    simp only [extend_value, sign_extend, Sail.BitVec.signExtend, BitVec.signExtend_eq]
    rfl
  have observation : (observe (c.base + 4#64) (.LOAD (0, r 11, r 6, false, 8))).run s =
      .ok (c.base + 4#64, some (c.width, 8), none) s := by
    change ((rX_bits (r 11)) >>= fun address => pure (_, some (address, 8), none)).run s = _
    rw [run_bind, read s src]
    rfl
  have known : (4, .long 0x0005b303, .LOAD (0, r 11, r 6, false, 8)) ∈ decodedSites := by simp [decodedSites]
  have ret := retireAt c h frame 4 (.long 0x0005b303) (.LOAD (0, r 11, r 6, false, 8)) known pc _ observation effect next
    ((read_put_other staged .x6 .nextPC _ (by decide)).trans
      ((read_put s .nextPC _).trans (congrArg some sequential)))
  simpa only [staged, sequential, advanceWord, next] using ret

theorem load12 (c : Context) (h : Entry c) {s : RAMMachine}
    (frame : frames c s)
    (pc : s.regs.get? .PC = some (c.base + 36#64))
    (src : s.regs.get? .x12 = some c.mask) :
    retireObserved.run s = .ok (some (c.base + 36#64, some (c.mask, 8), none))
      (advanceWord s (c.base + 40#64) .x6 (mappedBytes c.mapping c.mask 8)) := by
  let next := c.base + 40#64
  have sequential : c.base + 36#64 + 4#64 = next := by rw [BitVec.add_assoc]; rfl
  let staged := put s .nextPC (c.base + 36#64 + 4#64)
  have stagedFrame := framePut c frame .nextPC (c.base + 36#64 + 4#64) (by simp [modifiedRegister])
  have read (t : RAMMachine) (known : t.regs.get? .x12 = some c.mask) :
      (rX_bits (r 12)).run t = .ok c.mask t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x12 _ known]
  have source := read staged ((read_put_other s .nextPC .x12 _ (by decide)).trans src)
  have access := inputRead c h stagedFrame 2 (r 12) source
  have checked : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run staged = .ok () staged := rfl
  have effect : (executeSite (.LOAD (0, r 12, r 6, false, 8))).run staged =
      .ok (.Retire_Success ()) (put staged .x6 (mappedBytes c.mapping c.mask 8)) := by
    change (execute_LOAD 0 (r 12) (r 6) false 8).run staged = _
    simp only [execute_LOAD, run_bind, checked]
    erw [access]
    change (wX_bits _ (extend_value false (mappedBytes c.mapping (input c 2) 8)) >>=
      fun _ => pure RETIRE_SUCCESS).run staged = _
    simp only [extend_value, sign_extend, Sail.BitVec.signExtend, BitVec.signExtend_eq]
    rfl
  have observation : (observe (c.base + 36#64) (.LOAD (0, r 12, r 6, false, 8))).run s =
      .ok (c.base + 36#64, some (c.mask, 8), none) s := by
    change ((rX_bits (r 12)) >>= fun address => pure (_, some (address, 8), none)).run s = _
    rw [run_bind, read s src]
    rfl
  have known : (36, .long 0x00063303, .LOAD (0, r 12, r 6, false, 8)) ∈ decodedSites := by simp [decodedSites]
  have ret := retireAt c h frame 36 (.long 0x00063303) (.LOAD (0, r 12, r 6, false, 8)) known pc _ observation effect next
    ((read_put_other staged .x6 .nextPC _ (by decide)).trans
      ((read_put s .nextPC _).trans (congrArg some sequential)))
  simpa only [staged, sequential, advanceWord, next] using ret

theorem frameAdvance (c : Context) {s : RAMMachine} (frame : frames c s)
    (next : Address) (r : Register) (value : RegisterType r) (writable : modifiedRegister r) :
    frames c (advanceWord s next r value) :=
  framePut c (framePut c (framePut c frame .nextPC next (by simp [modifiedRegister]))
    r value writable) .PC next (by simp [modifiedRegister])

theorem advancePC (s : RAMMachine) (next : Address) (r : Register) (value : RegisterType r) :
    (advanceWord s next r value).regs.get? .PC = some next :=
  read_put _ _ _

theorem advanceOther (s : RAMMachine) (next : Address) (r q : Register)
    (value : RegisterType r) (hq : q ≠ .PC) (hn : q ≠ .nextPC) (hr : q ≠ r) :
    (advanceWord s next r value).regs.get? q = s.regs.get? q := by
  unfold advanceWord
  rw [read_put_other _ _ _ _ hq, read_put_other _ _ _ _ hr, read_put_other _ _ _ _ hn]

theorem storeStep (c : Context) (h : Entry c) {s : RAMMachine}
    (frame : frames c s) (pc : s.regs.get? .PC = some (c.base + 48#64))
    (word : Address) (data : s.regs.get? .x5 = some word)
    (pointer : s.regs.get? .x10 = some c.window) :
    retireObserved.run s = .ok (some (c.base + 48#64, none, some (c.window, 8)))
      (put (patchWord (put s .nextPC (c.base + 52#64)) c.physical word) .PC (c.base + 52#64)) := by
  let next := c.base + 52#64
  have sequential : c.base + 48#64 + 4#64 = next := by rw [BitVec.add_assoc]; rfl
  let staged := put s .nextPC (c.base + 48#64 + 4#64)
  have st := framePut c frame .nextPC (c.base + 48#64 + 4#64) (by simp [modifiedRegister])
  have readOutput (t : RAMMachine) (pointer : t.regs.get? .x10 = some c.window) :
      (rX_bits (r 10)).run t = .ok c.window t := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read t .x10 c.window pointer]
  have readData : (rX_bits (r 5)).run staged = .ok word staged := by
    have source : staged.regs.get? .x5 = some word := (read_put_other s .nextPC .x5 _ (by decide)).trans data
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read staged .x5 word source]
  have ram := h.platform.write staged st h.write
  have atPointer := readOutput staged ((read_put_other s .nextPC .x10 _ (by decide)).trans pointer)
  have writable := virtualWordWrite ram (h.inputsAligned 0) word
  have unmasked := ram.unmasked
  have access : (vmem_write (r 10) 0 8 word (.Store .Data) false false false).run staged =
      .ok (.Ok true) (patchWord staged c.physical word) := by
    change (rX_bits (.Regidx 10#5)).run staged = .ok c.window staged at atPointer
    simp only [EStateM.run] at atPointer unmasked writable
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, atPointer, unmasked, writable,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
  let op := instruction.STORE (0, r 5, r 10, 8)
  have effect : (executeSite op).run staged =
      .ok (.Retire_Success ()) (patchWord staged c.physical word) := by
    have checked : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
        "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run staged = .ok () staged := rfl
    have low : Sail.BitVec.extractLsb word 63 0 = word := BitVec.extractLsb'_eq_self
    change (execute_STORE 0 (r 5) (r 10) 8).run staged = _
    simp only [execute_STORE, run_bind, run_pure, checked, readData]
    erw [low, access]
    rfl
  have observed : (observe (c.base + 48#64) op).run s =
      .ok (c.base + 48#64, none, some (c.window, 8)) s := by
    change ((rX_bits (r 10)) >>= fun address => pure (_, none, some (address, 8))).run s = _
    rw [run_bind, readOutput s pointer]
    rfl
  have fetched : (fetch ()).run s = .ok (.F_Base 0x00553023) s := by
    have grant := fetchAt c h frame 48 (by decide) (by decide) pc
    have low : halfword 48 = 0x3023 := by decide +kernel
    have high : nextHalf c 48 = 0x0055 := by
      have offset : 48 + 2 ≠ bytes.length := by decide +kernel
      simp only [nextHalf, if_neg offset]
      decide +kernel
    rw [low, high] at grant
    exact grant
  have decode : (decodeEncoding (.long 0x00553023)).run s = .ok op s :=
    decodedAt s 48 _ op (by simp [decodedSites, op]) (compressedEnabled c h frame) (noLanding c h frame)
  have atNext : (patchWord staged c.physical word).regs.get? .nextPC = some next :=
    (read_put s .nextPC _).trans (congrArg some sequential)
  have ret := retireLong 0x00553023 op _ next _ pc fetched decode observed effect atNext
  simpa only [staged, sequential, next] using ret

theorem returnStep (c : Context) (h : Entry c) {s : RAMMachine}
    (frame : frames c s) (pc : s.regs.get? .PC = some (c.base + 54#64)) :
    retireObserved.run s = .ok (some (c.base + 54#64, none, none))
      (put (put (put s .nextPC (c.base + 54#64 + 2#64)) .nextPC c.target) .PC c.target) := by
  let staged := put s .nextPC (c.base + 54#64 + 2#64)
  have st := framePut c frame .nextPC (c.base + 54#64 + 2#64) (by simp [modifiedRegister])
  have link := (st.1 .x1 (by simp [modifiedRegister])).trans h.link
  have effect := run_link_return staged c.target _ link (read_put s .nextPC _) h.returnAligned
    (compressedEnabled c h st) (noLanding c h st)
  have fetched : (fetch ()).run s = .ok (.F_RVC 0x8082) s := by
    have grant := fetchAt c h frame 54 (by decide) (by decide) pc
    have known : halfword 54 = 0x8082 := by decide +kernel
    rw [known] at grant
    exact grant
  exact retireShort 0x8082 (.C_JR (r 1)) _ _ _ pc fetched
    (decodeSite54 s (compressedEnabled c h frame)) rfl effect
    (read_put staged .nextPC c.target)

end Quic.MaskHeader.RISCV64
