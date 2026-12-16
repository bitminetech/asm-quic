import Proofs.RISCV64ResidentWord
import Expected.QuicPhaseStartRISCV64
import Proofs.RISCV64WordRAM

/-! Compose the timer's exact instruction fetches with the ordinary Linux RAM
interface. Scalar execution lemmas are adapted from the checked TLS wrapper. -/
noncomputable section
namespace Quic.PhaseStart.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped (Event apart)
open Quic.PTOPeriodUncapped.RISCV64 (relativeAddress)

set_option maxRecDepth 1000000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private abbrev r : BitVec 5 → regidx := .Regidx

theorem decodeRegister (word : BitVec 5) (s : RAMMachine) :
    (encdec_reg_backwards word).run s = .ok (.Regidx (Sail.BitVec.extractLsb word 4 0)) s := rfl

theorem pauseEnabled (s : RAMMachine) : (currentlyEnabled .Ext_Zihintpause).run s = .ok true s := by
  simp only [currentlyEnabled, hartSupports, run_pure]

private theorem frameInit (p : Placement) (c : Call) : Frame p c c.initial :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, .refl _⟩

theorem frameReg {p : Placement} {c : Call} {s : RAMMachine} (h : Frame p c s)
    (reg : Register) (v : RegisterType reg) (changed : ¬ maintained reg) : Frame p c (put s reg v) := by
  refine ⟨?_, h.2, h.retains⟩
  intro q kept
  have ne : q ≠ reg := fun eq => changed (eq ▸ kept)
  exact (read_put_other _ _ _ _ ne).trans (h.1 q kept)

theorem wordRegs (s : RAMMachine) (addr v : Address) : (patchWord s addr v).regs = s.regs := by
  unfold patchWord
  generalize List.range 8 = bytes
  induction bytes generalizing s with
  | nil => rfl
  | cons i tail step => exact step _

theorem frameWord {p : Placement} {c : Call} {s : RAMMachine} (e : Entry p c)
    (h : Frame p c s) (loc value : Word) (allowed : loc ∈ writeLocations c) :
    Frame p c (patchWord s (p.physical loc) value) := by
  refine ⟨fun reg kept => ?_, ?_, h.retains.trans (.patchWordRAM s _ _)⟩
  · exact (congrArg (fun rs => rs.get? reg) (wordRegs s _ _)).trans (h.1 reg kept)
  · intro i outside
    refine (patchWord_outside s _ value i ?_).trans (h.2 i outside)
    intro j hj eq
    have ownsWord : owns p loc 8 i :=
      ⟨j, hj, (congrArg BitVec.toNat (e.contiguous loc allowed j hj)).trans eq.symm⟩
    unfold writeLocations at allowed
    rw [List.mem_append] at allowed
    rcases allowed with hs | hc
    · obtain ⟨n, hn, eqLoc⟩ := List.mem_map.mp hs
      exact outside (Or.inl ⟨n, List.mem_range.mp hn, eqLoc ▸ ownsWord⟩)
    · rcases List.mem_cons.mp hc with h0 | hc
      · exact outside (Or.inr ⟨phaseFirstOffset, by simp, h0 ▸ ownsWord⟩)
      · have h1 : loc = c.conn + previousUntilOffset := List.mem_singleton.mp hc
        exact outside (Or.inr ⟨previousUntilOffset, by simp, h1 ▸ ownsWord⟩)

theorem delta (base : Word) (n : Nat) (bound : n < 2^64) :
    (relativeAddress base n - base).toNat = n := by
  have cancel : relativeAddress base n - base = BitVec.ofNat 64 n := by unfold relativeAddress; bv_omega
  rw [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]

theorem advance (base : Word) (off width : Nat) :
    relativeAddress base off + BitVec.ofNat 64 width = relativeAddress base (off + width) := by
  unfold relativeAddress
  rw [BitVec.ofNat_add, BitVec.add_assoc]

theorem codeEven (c : Call) (p : Placement) (e : Entry p c) (off : Nat)
    (bound : off < bytes.length) (even : off % 2 = 0) :
    Sail.BitVec.access (relativeAddress c.base off) 0 = 0#1 := by
  have h := e.codeAlign
  have fit := e.codeExtent
  apply halfword_aligned_of_toNat
  simp only [relativeAddress, BitVec.toNat_add, BitVec.toNat_ofNat]
  have _ := bound
  omega

def stage (c : Call) (s : RAMMachine) (off width : Nat) : RAMMachine :=
  put s .nextPC (relativeAddress c.base (off + width))

theorem fetchAt (p : Placement) (c : Call) (s : RAMMachine) (e : Entry p c)
    (frame : Frame p c s) (off : Nat) (inside : off ∈ offsets)
    (pc : s.regs.get? .PC = some (relativeAddress c.base off)) :
    (fetch ()).run s = .ok
      (if isRVC (halfword off) then .F_RVC (halfword off)
        else .F_Base (highHalf (view p c.initial) c.base off ++ halfword off)) s := by
  have cases : ∀ n ∈ offsets, n < bytes.length ∧ n % 2 = 0 := by decide
  obtain ⟨bound, even⟩ := cases off inside
  exact fetch_from_mapping _ _ _ pc (codeEven c p e off bound even)
    (e.platform.cpu s frame).1
    (initialFetchGranules_to_fetchGranules (e.platform.fetch s frame off inside))

theorem compressedAt (p : Placement) (c : Call) (s after : RAMMachine) (e : Entry p c)
    (frame : Frame p c s) (off dest : Nat) (inside : off ∈ offsets) (kind : isRVC (halfword off) = true)
    (inst : instruction) (pc : s.regs.get? .PC = some (relativeAddress c.base off))
    (decoded : (encdec_compressed_backwards (halfword off)).run s = .ok inst s)
    (evt : observe c.base s = some event)
    (effect : (execute inst).run (stage c s off 2) = .ok (.Retire_Success ()) after)
    (next : after.regs.get? .nextPC = some (relativeAddress c.base dest)) :
    Fetched c.base s [event] (put after .PC (relativeAddress c.base dest)) := by
  have fetched := fetchAt p c s e frame off inside pc
  simp only [kind, if_true] at fetched
  have semantics := retire_compressed (after := after) execute _ inst _ (relativeAddress c.base dest) pc fetched decoded
  have advancePC : relativeAddress c.base off + 2#64 = relativeAddress c.base (off + 2) := advance _ _ _
  rw [advancePC] at semantics
  exact .next evt (semantics effect next) (.done _)

theorem baseAt (p : Placement) (c : Call) (s after : RAMMachine) (e : Entry p c)
    (frame : Frame p c s) (off dest : Nat) (inside : off ∈ offsets) (kind : isRVC (halfword off) = false)
    (fits : off + 4 ≤ bytes.length) (inst : instruction)
    (pc : s.regs.get? .PC = some (relativeAddress c.base off))
    (decoded : (encdec_backwards (halfword (off + 2) ++ halfword off)).run s = .ok inst s)
    (evt : observe c.base s = some event)
    (effect : (execute inst).run (stage c s off 4) = .ok (.Retire_Success ()) after)
    (next : after.regs.get? .nextPC = some (relativeAddress c.base dest)) :
    Fetched c.base s [event] (put after .PC (relativeAddress c.base dest)) := by
  have fetched := fetchAt p c s e frame off inside pc
  simp only [kind, Bool.false_eq_true, if_false, highHalf, if_pos fits] at fetched
  have semantics := retire_base (after := after) execute _ inst _ (relativeAddress c.base dest) pc fetched decoded
  have advancePC : relativeAddress c.base off + 4#64 = relativeAddress c.base (off + 4) := advance _ _ _
  rw [advancePC] at semantics
  exact .next evt (semantics effect next) (.done _)

theorem join {base : Word} {s q t : RAMMachine} {a b : List Event}
    (head : Fetched base s a q) (tail : Fetched base q b t) : Fetched base s (a ++ b) t := by
  induction head with
  | done => exact tail
  | next obs step _ ih => exact .next obs step (ih tail)


private theorem decode0 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 0)).run s = .ok (.C_ADDI16SP (-3)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode2 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 2)).run s = .ok (.C_SDSP (0, r 1)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode4 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 4)).run s = .ok (.C_SDSP (1, r 10)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode6 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 6)).run s = .ok (.C_SDSP (2, r 11)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode8 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 8)).run s = .ok (.C_LI (2, r 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode10 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 10)).run s = .ok (.C_SDSP (3, r 5)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode12 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword 14 ++ halfword 12)).run s = .ok (.LOAD (0x540, r 10, r 5, false, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode16 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword 18 ++ halfword 16)).run s = .ok (.STORE (0x7e8, r 5, r 10, 8)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode20 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 20)).run s = .ok (.C_ADDI4SPN (.Cregidx 3, 6)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode22 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (encdec_compressed_backwards (halfword 22)).run s = .ok (.C_ADDI4SPN (.Cregidx 4, 8)) s := by
  unfold encdec_compressed_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

private theorem decode24 (s : RAMMachine) (feature : (currentlyEnabled .Ext_Zicfilp).run s = .ok false s) :
    (encdec_backwards (halfword 26 ++ halfword 24)).run s = .ok (.JAL (-0x7408, r 1)) s := by
  unfold encdec_backwards
  simp (config := {decide := true}) only [↓run_bind, ↓run_pure, ↓run_map, decodeRegister,
    pauseEnabled, feature, ↓reduceIte]
  rfl

theorem registerWordWrite {s : RAMMachine} {address base offset physical : Address}
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (baseReg : regidx) (pointer : (rX_bits baseReg).run s = .ok base s) (addressAt : base + offset = address) (word : Address) :
    (vmem_write baseReg offset 8 word (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical word) := by
  have unmasked := ram.unmasked
  have writes := virtualWordWrite ram aligned word
  simp only [EStateM.run] at pointer unmasked writes
  simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, pointer, unmasked, writes, addressAt,
    SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
    ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
    Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]

theorem run_store_word {s : RAMMachine} {address base physical word : Address} (reg : regidx)
    (imm : BitVec 12) (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (baseReg : regidx) (pointer : (rX_bits baseReg).run s = .ok base s) (addressAt : base + sign_extend (m := 64) imm = address)
    (source : (rX_bits reg).run s = .ok word s) :
    (execute_STORE imm reg baseReg 8).run s = .ok (.Retire_Success ()) (patchWord s physical word) := by
  have writes := registerWordWrite ram aligned baseReg pointer addressAt word
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have low : (Sail.BitVec.extractLsb word ((Int.ofNat (8 : Nat)) * 8 - 1).toNat 0).setWidth (8 * 8) = word := by
    change (word.extractLsb' 0 64).setWidth 64 = word
    rw [BitVec.setWidth_eq, BitVec.extractLsb'_eq_self]
  simp only [execute_STORE, run_bind, run_pure, width, source]
  erw [low, writes]
  rfl

theorem add_immediate {s t : RAMMachine} (imm : BitVec 12) (src dst : regidx) (value : Address)
    (read : (rX_bits src).run s = .ok value s)
    (written : (wX_bits dst (value + imm.signExtend 64)).run s = .ok () t) :
    (execute_ITYPE imm src dst .ADDI).run s = .ok (.Retire_Success ()) t := by
  simp only [execute_ITYPE, run_bind, run_pure, read]
  rw [show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, written]
  rfl

theorem jump_link {s : RAMMachine} (imm : BitVec 21) (pc fall : Address)
    (atPC : s.regs.get? .PC = some pc) (atNext : s.regs.get? .nextPC = some fall)
    (aligned : Sail.BitVec.access (pc + imm.signExtend 64) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_JAL imm (.Regidx 1)).run s =
      .ok (.Retire_Success ()) (put (put s .nextPC (pc + imm.signExtend 64)) .x1 fall) := by
  have jump := permit_jump s (pc + imm.signExtend 64) aligned compressed
  simp only [execute_JAL, get_next_pc, run_bind,
    run_read s .nextPC fall atNext, run_read s .PC pc atPC,
    show sign_extend (m := 64) imm = imm.signExtend 64 from rfl, jump]
  rfl

theorem stackNat (p : Placement) (c : Call) (e : Entry p c) :
    (frameBase c).toNat = c.stack.toNat - 48 :=
  BitVec.toNat_sub_of_le (x := c.stack) (y := 48#64) e.stackLow

theorem slotAlign (p : Placement) (c : Call) (e : Entry p c) (i : Nat) :
    (slot c i).toNat % 8 = 0 := by
  have align := e.stackAlign
  have h := stackNat p c e
  simp only [slot, relativeAddress, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd
    _ (by decide : 8 ∣ 2^64), h]
  omega

theorem connAlign (p : Placement) (c : Call) (e : Entry p c) (off : Nat) (aligned : off % 8 = 0) :
    (c.conn + BitVec.ofNat 64 off).toNat % 8 = 0 := by
  have h := e.connExtent.1
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  omega

theorem stackLoc (c : Call) (i : Nat) (h : i < 5) : slot c i ∈ writeLocations c := by
  unfold writeLocations
  exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_range.mpr h, rfl⟩)

theorem firstLoc (c : Call) : c.conn + phaseFirstOffset ∈ writeLocations c := by
  unfold writeLocations
  exact List.mem_append_right _ (by simp)

theorem nextAlong (c : Call) (s : RAMMachine) (off width : Nat) :
    (stage c s off width).regs.get? .nextPC = some (relativeAddress c.base (off + width)) :=
  read_put _ _ _

theorem storedNext (c : Call) (s : RAMMachine) (off width : Nat) (a v : Address) :
    (patchWord (stage c s off width) a v).regs.get? .nextPC =
      some (relativeAddress c.base (off + width)) :=
  (congrArg (·.get? .nextPC) (wordRegs (stage c s off width) a v)).trans (nextAlong c s off width)

theorem plainAt (base : Word) (s : RAMMachine) (off : Nat)
    (pc : s.regs.get? .PC = some (relativeAddress base off))
    (none : ∀ i ∈ [2,4,6,10,12,16,30,32,34,64,66,72], off ≠ i)
    (bound : off < 2^64) :
    observe base s = some (relativeAddress base off, Option.none, Option.none) := by
  unfold observe
  rw [pc]
  change (match (relativeAddress base off - base).toNat with
    | 2 => _
    | 4 => _
    | 6 => _
    | 10 => _
    | 12 => _
    | 16 => _
    | 30 => _
    | 32 => _
    | 34 => _
    | 64 => _
    | 66 => _
    | 72 => _
    | _ => _) = _
  rw [delta base off bound]
  simp at none
  split <;> simp_all

theorem wordMem (s t : RAMMachine) (addr value : Address) (same : s.mem = t.mem) :
    (patchWord s addr value).mem = (patchWord t addr value).mem := by
  unfold patchWord
  generalize List.range 8 = indices
  induction indices generalizing s t with
  | nil => exact same
  | cons i rest ih =>
    apply ih _ _
    change s.mem.insert _ _ = t.mem.insert _ _
    rw [same]


private def savedFrame (p : Placement) (c : Call) : RAMMachine :=
  let m := patchWord c.initial (p.physical (slot c 0)) c.returnPC
  let m := patchWord m (p.physical (slot c 1)) c.conn
  patchWord m (p.physical (slot c 2)) c.clock

private def firstTrace (c : Call) : List Event := (prefixTrace c).take 4

private theorem saveFrame (p : Placement) (c : Call) (e : Entry p c) :
    ∃ q, Fetched c.base c.initial (firstTrace c) q ∧ q.mem = (savedFrame p c).mem ∧
      Frame p c q ∧ q.regs.get? .PC = some (relativeAddress c.base 8) ∧
      q.regs.get? .x2 = some (frameBase c) ∧ q.regs.get? .x10 = some c.conn := by
  let s0 := c.initial
  let f := frameBase c
  have fr0 : Frame p c s0 := frameInit p c
  have pc0 : s0.regs.get? .PC = some (relativeAddress c.base 0) := by
    simpa only [relativeAddress, BitVec.add_zero] using e.pc
  let z0 := stage c s0 0 2
  have fz0 : Frame p c z0 := frameReg fr0 .nextPC _ (by simp [maintained])
  have read0Reg : z0.regs.get? .x2 = some c.stack := by
    simp (disch := decide) only [z0, s0, s0, stage, wordRegs, read_put, read_put_other,
      e.stack, e.conn, e.link, e.clock]
  have read0 : (rX_bits (r 2)).run z0 = .ok c.stack z0 := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read z0 .x2 c.stack read0Reg
  let y0 := put z0 .x2 f
  have fy0 : Frame p c y0 := frameReg fz0 .x2 _ (by simp [maintained])
  have exec0 : (execute (.C_ADDI16SP (-3))).run z0 = .ok (.Retire_Success ()) y0 := by
    change (execute_ITYPE (-48) (r 2) (r 2) .ADDI).run z0 =
      .ok (.Retire_Success ()) y0
    refine add_immediate (-48) (r 2) (r 2) c.stack read0 ?_
    have eql : c.stack + (-48 : Word) = f := by unfold f frameBase; bv_omega
    change EStateM.Result.ok () (put z0 .x2 (c.stack + (-48 : Word))) = EStateM.Result.ok () y0
    rw [eql]
  have observe0 := plainAt c.base s0 0 pc0 (by decide) (by decide)
  let s2 := put y0 .PC (relativeAddress c.base 2)
  have fr2 : Frame p c s2 := frameReg fy0 .PC _ (by simp [maintained])
  have pc2 : s2.regs.get? .PC = some (relativeAddress c.base 2) := read_put _ _ _
  have step0 := compressedAt p c s0 y0 e fr0 0 2 (by decide) (by decide)
    (.C_ADDI16SP (-3)) pc0 (decode0 s0 (e.platform.cpu s0 fr0).1) observe0
    exec0 ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x2)).trans (nextAlong c s0 0 2))
  let z2 := stage c s2 2 2
  have fz2 : Frame p c z2 := frameReg fr2 .nextPC _ (by simp [maintained])
  have read2Reg : z2.regs.get? .x2 = some f := by
    simp (disch := decide) only [z2, s2, y0, z0, s0, stage, wordRegs, read_put, read_put_other,
      e.stack, e.conn, e.link, e.clock]
  have read2 : (rX_bits (r 2)).run z2 = .ok f z2 := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read z2 .x2 f read2Reg
  have data2Reg : z2.regs.get? .x1 = some c.returnPC := by
    simp (disch := decide) only [z2, s2, y0, z0, s0, stage, wordRegs, read_put, read_put_other,
      e.stack, e.conn, e.link, e.clock]
  have data2 : (rX_bits (r 1)).run z2 = .ok c.returnPC z2 := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read z2 .x1 c.returnPC data2Reg
  let y2 := patchWord z2 (p.physical (slot c 0)) c.returnPC
  have fy2 : Frame p c y2 := frameWord e fz2 _ _ (stackLoc c 0 (by decide))
  have exec2 : (execute (.C_SDSP (0, r 1))).run z2 = .ok (.Retire_Success ()) y2 := by
    change (execute_STORE 0 (r 1) (r 2) 8).run z2 = .ok (.Retire_Success ()) y2
    exact run_store_word (r 1) 0 (e.platform.store z2 fz2 _ (stackLoc c 0 (by decide)))
      (slotAlign p c e 0) (r 2) read2 (by rfl) data2
  have addrReg2 : s2.regs.get? .x2 = some f := by
    exact (read_put_other _ _ _ _ (by decide)).symm.trans read2Reg
  have observe2 : observe c.base s2 = some (relativeAddress c.base 2, none, some (slot c 0, 8)) := by
    unfold observe
    rw [pc2]
    simp only [bind, Option.bind_some, delta c.base 2 (by decide)]
    change (s2.regs.get? .x2).bind _ = _
    rw [addrReg2]
    change some (relativeAddress c.base 2, none, some (f, 8)) =
      some (relativeAddress c.base 2, none, some (f + 0#64, 8))
    rw [BitVec.add_zero]
  let s4 := put y2 .PC (relativeAddress c.base 4)
  have fr4 : Frame p c s4 := frameReg fy2 .PC _ (by simp [maintained])
  have pc4 : s4.regs.get? .PC = some (relativeAddress c.base 4) := read_put _ _ _
  have step2 := compressedAt p c s2 y2 e fr2 2 4 (by decide) (by decide)
    (.C_SDSP (0, r 1)) pc2 (decode2 s2 (e.platform.cpu s2 fr2).1) observe2
    exec2 (storedNext c s2 2 2 _ _)
  let z4 := stage c s4 4 2
  have fz4 : Frame p c z4 := frameReg fr4 .nextPC _ (by simp [maintained])
  have read4Reg : z4.regs.get? .x2 = some f := by
    simp (disch := decide) only [z4, s4, s2, y0, z0, y2, z2, s0, stage, wordRegs, read_put, read_put_other,
      e.stack, e.conn, e.link, e.clock]
  have read4 : (rX_bits (r 2)).run z4 = .ok f z4 := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read z4 .x2 f read4Reg
  have data4Reg : z4.regs.get? .x10 = some c.conn := by
    simp (disch := decide) only [z4, s4, s2, y0, z0, y2, z2, s0, stage, wordRegs, read_put, read_put_other,
      e.stack, e.conn, e.link, e.clock]
  have data4 : (rX_bits (r 10)).run z4 = .ok c.conn z4 := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read z4 .x10 c.conn data4Reg
  let y4 := patchWord z4 (p.physical (slot c 1)) c.conn
  have fy4 : Frame p c y4 := frameWord e fz4 _ _ (stackLoc c 1 (by decide))
  have exec4 : (execute (.C_SDSP (1, r 10))).run z4 = .ok (.Retire_Success ()) y4 := by
    change (execute_STORE 8 (r 10) (r 2) 8).run z4 = .ok (.Retire_Success ()) y4
    exact run_store_word (r 10) 8 (e.platform.store z4 fz4 _ (stackLoc c 1 (by decide)))
      (slotAlign p c e 1) (r 2) read4 (by rfl) data4
  have addrReg4 : s4.regs.get? .x2 = some f := by
    exact (read_put_other _ _ _ _ (by decide)).symm.trans read4Reg
  have observe4 : observe c.base s4 = some (relativeAddress c.base 4, none, some (slot c 1, 8)) := by
    unfold observe
    rw [pc4]
    simp only [bind, Option.bind_some, delta c.base 4 (by decide)]
    change (s4.regs.get? .x2).bind _ = _
    rw [addrReg4]
    rfl
  let s6 := put y4 .PC (relativeAddress c.base 6)
  have fr6 : Frame p c s6 := frameReg fy4 .PC _ (by simp [maintained])
  have pc6 : s6.regs.get? .PC = some (relativeAddress c.base 6) := read_put _ _ _
  have step4 := compressedAt p c s4 y4 e fr4 4 6 (by decide) (by decide)
    (.C_SDSP (1, r 10)) pc4 (decode4 s4 (e.platform.cpu s4 fr4).1) observe4
    exec4 (storedNext c s4 4 2 _ _)
  let z6 := stage c s6 6 2
  have fz6 : Frame p c z6 := frameReg fr6 .nextPC _ (by simp [maintained])
  have read6Reg : z6.regs.get? .x2 = some f := by
    simp (disch := decide) only [z6, s6, s2, s4, y0, z0, y2, z2, y4, z4, s0, stage, wordRegs, read_put, read_put_other,
      e.stack, e.conn, e.link, e.clock]
  have read6 : (rX_bits (r 2)).run z6 = .ok f z6 := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read z6 .x2 f read6Reg
  have data6Reg : z6.regs.get? .x11 = some c.clock := by
    simp (disch := decide) only [z6, s6, s2, s4, y0, z0, y2, z2, y4, z4, s0, stage, wordRegs, read_put, read_put_other,
      e.stack, e.conn, e.link, e.clock]
  have data6 : (rX_bits (r 11)).run z6 = .ok c.clock z6 := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read z6 .x11 c.clock data6Reg
  let y6 := patchWord z6 (p.physical (slot c 2)) c.clock
  have fy6 : Frame p c y6 := frameWord e fz6 _ _ (stackLoc c 2 (by decide))
  have exec6 : (execute (.C_SDSP (2, r 11))).run z6 = .ok (.Retire_Success ()) y6 := by
    change (execute_STORE 16 (r 11) (r 2) 8).run z6 = .ok (.Retire_Success ()) y6
    exact run_store_word (r 11) 16 (e.platform.store z6 fz6 _ (stackLoc c 2 (by decide)))
      (slotAlign p c e 2) (r 2) read6 (by rfl) data6
  have addrReg6 : s6.regs.get? .x2 = some f := by
    exact (read_put_other _ _ _ _ (by decide)).symm.trans read6Reg
  have observe6 : observe c.base s6 = some (relativeAddress c.base 6, none, some (slot c 2, 8)) := by
    unfold observe
    rw [pc6]
    simp only [bind, Option.bind_some, delta c.base 6 (by decide)]
    change (s6.regs.get? .x2).bind _ = _
    rw [addrReg6]
    rfl
  let s8 := put y6 .PC (relativeAddress c.base 8)
  have fr8 : Frame p c s8 := frameReg fy6 .PC _ (by simp [maintained])
  have pc8 : s8.regs.get? .PC = some (relativeAddress c.base 8) := read_put _ _ _
  have step6 := compressedAt p c s6 y6 e fr6 6 8 (by decide) (by decide)
    (.C_SDSP (2, r 11)) pc6 (decode6 s6 (e.platform.cpu s6 fr6).1) observe6
    exec6 (storedNext c s6 6 2 _ _)

  have history : Fetched c.base c.initial (firstTrace c) s8 :=
    join step0 (join step2 (join step4 step6))
  have mem : s8.mem = (savedFrame p c).mem := by
    change y6.mem = _
    apply wordMem
    change y4.mem = _
    apply wordMem
    change y2.mem = _
    apply wordMem
    rfl
  have sp : s8.regs.get? .x2 = some (frameBase c) := by
    simp (disch := decide) only [s8, y6, z6, s6, y4, z4, s4, y2, z2, s2, y0, z0, s0,
      stage, wordRegs, read_put, read_put_other, f]
  have conn : s8.regs.get? .x10 = some c.conn := by
    simp (disch := decide) only [s8, y6, z6, s6, y4, z4, s4, y2, z2, s2, y0, z0, s0,
      stage, wordRegs, read_put, read_put_other, e.conn]
  exact ⟨s8, history, mem, fr8, pc8, sp, conn⟩

theorem mapped_word_bit (m : LinuxMapping) (p : Address) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) :
    (mappedBytes m p n).getLsbD (8 * byte + i) = (m.byteAt (p + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing p byte with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      have first : byte = 0 := by omega
      subst byte
      simp [mappedBytes]
    | succ n =>
      change (mappedBytes m (p + 1#64) (n + 1) ++ m.byteAt p).getLsbD (8 * byte + i) = _
      rw [BitVec.getLsbD_append]
      cases byte with
      | zero => simp [bit]
      | succ byte =>
        have above : ¬8 * (byte + 1) + i < 8 := by omega
        have left : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
        simp only [above, if_false, left]
        rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl,
          ← BitVec.ofNat_add, Nat.add_comm 1 byte]


theorem mappedCongr (a b : LinuxMapping) (loc : Word)
    (same : ∀ i < 8, a.byteAt (relativeAddress loc i) = b.byteAt (relativeAddress loc i)) :
    mappedBytes a loc 8 = mappedBytes b loc 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have idx : 8 * (i / 8) + i % 8 = i := by omega
  have byte : i / 8 < 8 := by omega
  have bit : i % 8 < 8 := by omega
  conv => lhs; rw [← idx, mapped_word_bit a loc 8 _ _ byte bit]
  conv => rhs; rw [← idx, mapped_word_bit b loc 8 _ _ byte bit]
  exact congrArg (·.getLsbD (i % 8)) (same _ byte)

theorem mappedInput (p : Placement) (c : Call) (e : Entry p c) (s : RAMMachine)
    (frame : Frame p c s) (loc : Word) (kept : loc ∈ keptInputs c) :
    mappedBytes (view p s) loc 8 = mappedBytes (view p c.initial) loc 8 :=
  mappedCongr _ _ loc (fun i hi => congrArg (·.getD 0) (frame.2 _ (e.keptSeparate loc kept i hi)))

private theorem signed_word (data : BitVec 64) :
    extend_value (k_n := 64) false data = data := by
  simp [extend_value, sign_extend, Sail.BitVec.signExtend]

theorem executeLoad (s t : RAMMachine) (rs rd : regidx) (imm : BitVec 12) (data : Word)
    (read : (vmem_read rs (sign_extend (m := 64) imm) 8 (.Load .Data) false false false).run s =
      .ok (.Ok data) s) (write : (wX_bits rd data).run s = .ok () t) :
    (execute_LOAD imm rs rd false 8).run s = .ok (.Retire_Success ()) t := by
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
    "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [read]
  change (wX_bits rd (extend_value false data) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [signed_word]
  simp only [run_bind, write, run_pure, RETIRE_SUCCESS]

theorem loadMapped (p : Placement) (c : Call) (s : RAMMachine) (e : Entry p c)
    (frame : Frame p c s) (reg : regidx) (pointer loc : Word) (imm : BitVec 12)
    (locEq : pointer + sign_extend (m := 64) imm = loc)
    (readable : loc ∈ writeLocations c ++ keptInputs c) (aligned : loc.toNat % 8 = 0)
    (source : (rX_bits reg).run s = .ok pointer s) :
    (vmem_read reg (sign_extend (m := 64) imm) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (view p s) loc 8)) s := by
  have lease := e.platform.store s frame (slot c 4) (stackLoc c 4 (by decide))
  obtain ⟨status, atStatus, mprv⟩ := lease.mstatus
  obtain ⟨mode, modeEq⟩ := e.platform.userMode s frame
  obtain ⟨ram, unm⟩ := e.platform.read s frame loc readable
  rw [← locEq] at ram unm aligned ⊢
  exact registerWordRead reg source unm status mode atStatus mprv lease.user modeEq ram aligned

private def middleTrace (c : Call) : List Event := ((prefixTrace c).drop 4).take 4

private theorem prepareWords (p : Placement) (c : Call) (e : Entry p c) (s8 : RAMMachine)
    (fr8 : Frame p c s8) (pc8 : s8.regs.get? .PC = some (relativeAddress c.base 8))
    (sp8 : s8.regs.get? .x2 = some (frameBase c)) (conn8 : s8.regs.get? .x10 = some c.conn)
    (mem8 : s8.mem = (savedFrame p c).mem) :
    ∃ q, Fetched c.base s8 (middleTrace c) q ∧ q.mem = (prefixMemory p c).mem ∧
      Frame p c q ∧ q.regs.get? .PC = some (relativeAddress c.base 20) ∧
      q.regs.get? .x2 = some (frameBase c) ∧ q.regs.get? .x10 = some c.conn := by
  let f := frameBase c
  let z8 := stage c s8 8 2
  have fz8 : Frame p c z8 := frameReg fr8 .nextPC _ (by simp [maintained])
  have read8 : (rX_bits (r 0)).run z8 = .ok 0 z8 := rfl
  let y8 := put z8 .x5 2
  have fy8 : Frame p c y8 := frameReg fz8 .x5 _ (by simp [maintained])
  have exec8 : (execute (.C_LI (2, r 5))).run z8 = .ok (.Retire_Success ()) y8 := by
    change (execute_ITYPE 2 (r 0) (r 5) .ADDI).run z8 =
      .ok (.Retire_Success ()) y8
    refine add_immediate 2 (r 0) (r 5) 0 read8 ?_
    rfl
  have observe8 := plainAt c.base s8 8 pc8 (by decide) (by decide)
  let s10 := put y8 .PC (relativeAddress c.base 10)
  have fr10 : Frame p c s10 := frameReg fy8 .PC _ (by simp [maintained])
  have pc10 : s10.regs.get? .PC = some (relativeAddress c.base 10) := read_put _ _ _
  have step8 := compressedAt p c s8 y8 e fr8 8 10 (by decide) (by decide)
    (.C_LI (2, r 5)) pc8 (decode8 s8 (e.platform.cpu s8 fr8).1) observe8
    exec8 ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x5)).trans (nextAlong c s8 8 2))
  let z10 := stage c s10 10 2
  have fz10 : Frame p c z10 := frameReg fr10 .nextPC _ (by simp [maintained])
  have read10Reg : z10.regs.get? .x2 = some f := by
    simp (disch := decide) only [z10, s10, y8, z8, stage, wordRegs, read_put, read_put_other,
      sp8, conn8, f]
  have read10 : (rX_bits (r 2)).run z10 = .ok f z10 := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read z10 .x2 f read10Reg
  have data10Reg : z10.regs.get? .x5 = some 2 := by
    simp (disch := decide) only [z10, s10, y8, z8, stage, wordRegs, read_put, read_put_other,
      sp8, conn8, f]
  have data10 : (rX_bits (r 5)).run z10 = .ok 2 z10 := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read z10 .x5 2 data10Reg
  let y10 := patchWord z10 (p.physical (slot c 3)) 2
  have fy10 : Frame p c y10 := frameWord e fz10 _ _ (stackLoc c 3 (by decide))
  have exec10 : (execute (.C_SDSP (3, r 5))).run z10 = .ok (.Retire_Success ()) y10 := by
    change (execute_STORE 24 (r 5) (r 2) 8).run z10 = .ok (.Retire_Success ()) y10
    exact run_store_word (r 5) 24 (e.platform.store z10 fz10 _ (stackLoc c 3 (by decide)))
      (slotAlign p c e 3) (r 2) read10 (by rfl) data10
  have addrReg10 : s10.regs.get? .x2 = some f := by
    exact (read_put_other _ _ _ _ (by decide)).symm.trans read10Reg
  have observe10 : observe c.base s10 = some (relativeAddress c.base 10, none, some (slot c 3, 8)) := by
    unfold observe
    rw [pc10]
    simp only [bind, Option.bind_some, delta c.base 10 (by decide)]
    change (s10.regs.get? .x2).bind _ = _
    rw [addrReg10]
    rfl
  let s12 := put y10 .PC (relativeAddress c.base 12)
  have fr12 : Frame p c s12 := frameReg fy10 .PC _ (by simp [maintained])
  have pc12 : s12.regs.get? .PC = some (relativeAddress c.base 12) := read_put _ _ _
  have step10 := compressedAt p c s10 y10 e fr10 10 12 (by decide) (by decide)
    (.C_SDSP (3, r 5)) pc10 (decode10 s10 (e.platform.cpu s10 fr10).1) observe10
    exec10 (storedNext c s10 10 2 _ _)
  let z12 := stage c s12 12 4
  have fz12 : Frame p c z12 := frameReg fr12 .nextPC _ (by simp [maintained])
  have read12Reg : z12.regs.get? .x10 = some c.conn := by
    simp (disch := decide) only [z12, s12, s10, y8, z8, y10, z10, stage, wordRegs, read_put, read_put_other,
      sp8, conn8, f]
  have read12 : (rX_bits (r 10)).run z12 = .ok c.conn z12 := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read z12 .x10 c.conn read12Reg
  let next := nextPN p c
  let y12 := put z12 .x5 next
  have fy12 : Frame p c y12 := frameReg fz12 .x5 _ (by simp [maintained])
  have load12 := loadMapped p c z12 e fz12 (r 10) c.conn (c.conn + nextOffset) 0x540 rfl
    (List.mem_append_right _ (by simp [keptInputs])) (connAlign p c e 0x540 (by decide)) read12
  rw [mappedInput p c e z12 fz12 _ (by simp [keptInputs])] at load12
  have exec12 : (execute (.LOAD (0x540, r 10, r 5, false, 8))).run z12 = .ok (.Retire_Success ()) y12 :=
    executeLoad z12 y12 (r 10) (r 5) 0x540 next load12 rfl
  have conn12 : s12.regs.get? .x10 = some c.conn :=
    (read_put_other _ _ _ _ (by decide : Register.x10 ≠ .nextPC)).symm.trans read12Reg
  have observe12 : observe c.base s12 = some (relativeAddress c.base 12, some (c.conn + nextOffset, 8), none) := by
    unfold observe
    rw [pc12]
    simp only [bind, Option.bind_some, delta c.base 12 (by decide), conn12]
    rfl
  let s16 := put y12 .PC (relativeAddress c.base 16)
  have fr16 : Frame p c s16 := frameReg fy12 .PC _ (by simp [maintained])
  have pc16 : s16.regs.get? .PC = some (relativeAddress c.base 16) := read_put _ _ _
  have step12 := baseAt p c s12 y12 e fr12 12 16 (by decide) (by decide) (by decide)
    (.LOAD (0x540, r 10, r 5, false, 8)) pc12 (decode12 s12 (e.platform.cpu s12 fr12).2) observe12
    exec12 ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x5)).trans (nextAlong c s12 12 4))
  let z16 := stage c s16 16 4
  have fz16 : Frame p c z16 := frameReg fr16 .nextPC _ (by simp [maintained])
  have read16Reg : z16.regs.get? .x10 = some c.conn := by
    simp (disch := decide) only [z16, s16, y12, z12, stage, read_put_other, conn12]
  have read16 : (rX_bits (r 10)).run z16 = .ok c.conn z16 := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read z16 .x10 c.conn read16Reg
  have data16Reg : z16.regs.get? .x5 = some next := by
    simp (disch := decide) only [z16, s16, y12, stage, read_put, read_put_other]
  have data16 : (rX_bits (r 5)).run z16 = .ok next z16 := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read z16 .x5 next data16Reg
  let y16 := patchWord z16 (p.physical (c.conn + phaseFirstOffset)) next
  have fy16 : Frame p c y16 := frameWord e fz16 _ _ (firstLoc c)
  have exec16 : (execute (.STORE (0x7e8, r 5, r 10, 8))).run z16 = .ok (.Retire_Success ()) y16 :=
    run_store_word (r 5) 0x7e8 (e.platform.store z16 fz16 _ (firstLoc c))
      (connAlign p c e 0x7e8 (by decide)) (r 10) read16 rfl data16
  have addrReg16 : s16.regs.get? .x10 = some c.conn :=
    (read_put_other _ _ _ _ (by decide)).symm.trans read16Reg
  have observe16 : observe c.base s16 = some (relativeAddress c.base 16, none, some (c.conn + phaseFirstOffset, 8)) := by
    unfold observe
    rw [pc16]
    simp only [bind, Option.bind_some, delta c.base 16 (by decide), addrReg16]
    rfl
  let s20 := put y16 .PC (relativeAddress c.base 20)
  have fr20 : Frame p c s20 := frameReg fy16 .PC _ (by simp [maintained])
  have pc20 : s20.regs.get? .PC = some (relativeAddress c.base 20) := read_put _ _ _
  have step16 := baseAt p c s16 y16 e fr16 16 20 (by decide) (by decide) (by decide)
    (.STORE (0x7e8, r 5, r 10, 8)) pc16 (decode16 s16 (e.platform.cpu s16 fr16).2) observe16
    exec16 (storedNext c s16 16 4 _ _)

  have history : Fetched c.base s8 (middleTrace c) s20 := join step8 (join step10 (join step12 step16))
  have mem : s20.mem = (prefixMemory p c).mem := by
    change y16.mem = _
    apply wordMem
    change y10.mem = _
    exact wordMem _ _ _ _ mem8
  have sp : s20.regs.get? .x2 = some (frameBase c) := by
    simp (disch := decide) only [s20, y16, z16, s16, y12, z12, s12, y10, z10, s10, y8, z8,
      stage, wordRegs, read_put, read_put_other, sp8]
  have conn : s20.regs.get? .x10 = some c.conn := by
    simp (disch := decide) only [s20, y16, z16, s16, y12, z12, s12, y10, z10, s10, y8, z8,
      stage, wordRegs, read_put, read_put_other, conn8]
  exact ⟨s20, history, mem, fr20, pc20, sp, conn⟩

private def linkTrace (c : Call) : List Event := (prefixTrace c).drop 8

private theorem callLeaf (p : Placement) (c : Call) (e : Entry p c) (s20 : RAMMachine)
    (fr20 : Frame p c s20) (pc20 : s20.regs.get? .PC = some (relativeAddress c.base 20))
    (sp20 : s20.regs.get? .x2 = some (frameBase c)) (conn20 : s20.regs.get? .x10 = some c.conn) :
    ∃ t, Fetched c.base s20 (linkTrace c) t ∧ t.mem = s20.mem ∧ Frame p c t ∧
      t.regs.get? .PC = some (ptoBase c) ∧ t.regs.get? .x1 = some (continuation c) ∧
      t.regs.get? .x2 = some (frameBase c) ∧ t.regs.get? .x10 = some c.conn ∧
      t.regs.get? .x11 = some (slot c 3) ∧ t.regs.get? .x12 = some (slot c 4) := by
  let f := frameBase c
  let z20 := stage c s20 20 2
  have fz20 : Frame p c z20 := frameReg fr20 .nextPC _ (by simp [maintained])
  have read20Reg : z20.regs.get? .x2 = some f := by
    simp (disch := decide) only [z20, stage, wordRegs, read_put, read_put_other,
      sp20, conn20, f]
  have read20 : (rX_bits (r 2)).run z20 = .ok f z20 := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read z20 .x2 f read20Reg
  let y20 := put z20 .x11 (slot c 3)
  have fy20 : Frame p c y20 := frameReg fz20 .x11 _ (by simp [maintained])
  have exec20 : (execute (.C_ADDI4SPN (.Cregidx 3, 6))).run z20 = .ok (.Retire_Success ()) y20 := by
    change (execute_ITYPE 24 (r 2) (r 11) .ADDI).run z20 =
      .ok (.Retire_Success ()) y20
    refine add_immediate 24 (r 2) (r 11) f read20 ?_
    rfl
  have observe20 := plainAt c.base s20 20 pc20 (by decide) (by decide)
  let s22 := put y20 .PC (relativeAddress c.base 22)
  have fr22 : Frame p c s22 := frameReg fy20 .PC _ (by simp [maintained])
  have pc22 : s22.regs.get? .PC = some (relativeAddress c.base 22) := read_put _ _ _
  have step20 := compressedAt p c s20 y20 e fr20 20 22 (by decide) (by decide)
    (.C_ADDI4SPN (.Cregidx 3, 6)) pc20 (decode20 s20 (e.platform.cpu s20 fr20).1) observe20
    exec20 ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x11)).trans (nextAlong c s20 20 2))
  let z22 := stage c s22 22 2
  have fz22 : Frame p c z22 := frameReg fr22 .nextPC _ (by simp [maintained])
  have read22Reg : z22.regs.get? .x2 = some f := by
    simp (disch := decide) only [z22, s22, y20, z20, stage, wordRegs, read_put, read_put_other,
      sp20, conn20, f]
  have read22 : (rX_bits (r 2)).run z22 = .ok f z22 := by
    simpa [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg] using run_read z22 .x2 f read22Reg
  let y22 := put z22 .x12 (slot c 4)
  have fy22 : Frame p c y22 := frameReg fz22 .x12 _ (by simp [maintained])
  have exec22 : (execute (.C_ADDI4SPN (.Cregidx 4, 8))).run z22 = .ok (.Retire_Success ()) y22 := by
    change (execute_ITYPE 32 (r 2) (r 12) .ADDI).run z22 =
      .ok (.Retire_Success ()) y22
    refine add_immediate 32 (r 2) (r 12) f read22 ?_
    rfl
  have observe22 := plainAt c.base s22 22 pc22 (by decide) (by decide)
  let s24 := put y22 .PC (relativeAddress c.base 24)
  have fr24 : Frame p c s24 := frameReg fy22 .PC _ (by simp [maintained])
  have pc24 : s24.regs.get? .PC = some (relativeAddress c.base 24) := read_put _ _ _
  have step22 := compressedAt p c s22 y22 e fr22 22 24 (by decide) (by decide)
    (.C_ADDI4SPN (.Cregidx 4, 8)) pc22 (decode22 s22 (e.platform.cpu s22 fr22).1) observe22
    exec22 ((read_put_other _ _ _ _ (by decide : Register.nextPC ≠ .x12)).trans (nextAlong c s22 22 2))
  let z24 := stage c s24 24 4
  let jump := relativeAddress c.base 24 + (-0x7408 : BitVec 21).signExtend 64
  have dest : jump = ptoBase c := by
    unfold jump relativeAddress ptoBase
    change c.base + 24#64 + (-0x7408 : Word) = _
    bv_omega
  have ptoEven : Sail.BitVec.access jump 0 = 0#1 := by
    rw [dest]
    apply halfword_aligned_of_toNat
    have h := BitVec.toNat_sub_of_le (x := c.base) (y := 0x73f0#64) e.ptoLow
    have a := e.codeAlign
    change (c.base - 0x73f0#64).toNat % 2 = 0
    rw [h]
    change (c.base.toNat - 29680) % 2 = 0
    have low := e.ptoLow
    omega
  have fz24 : Frame p c z24 := frameReg fr24 .nextPC _ (by simp [maintained])
  let y24 := put (put z24 .nextPC jump) .x1 (continuation c)
  have fy24 : Frame p c y24 :=
    frameReg (frameReg fz24 .nextPC _ (by simp [maintained])) .x1 _ (by simp [maintained])
  have exec24 : (execute (.JAL (-0x7408, r 1))).run z24 = .ok (.Retire_Success ()) y24 :=
    jump_link (-0x7408) (relativeAddress c.base 24) (continuation c)
      ((read_put_other _ _ _ _ (by decide)).trans pc24) (read_put _ _ _) ptoEven (e.platform.cpu z24 fz24).1
  have observe24 := plainAt c.base s24 24 pc24 (by decide) (by decide)
  have terminal : y24.regs.get? .nextPC = some (ptoBase c) :=
    (read_put_other _ _ _ _ (by decide)).trans ((read_put _ _ _).trans (congrArg some dest))
  let final := put y24 .PC (ptoBase c)
  have step24 : Fetched c.base s24 [(relativeAddress c.base 24, none, none)] final := by
    have fetched := fetchAt p c s24 e fr24 24 (by decide) pc24
    have exec : (execute (.JAL (-0x7408, r 1))).run (put s24 .nextPC (relativeAddress c.base 24 + 4#64)) =
        .ok (.Retire_Success ()) y24 := by
      rw [show relativeAddress c.base 24 + 4#64 = relativeAddress c.base 28 from advance _ _ _]
      exact exec24
    exact .next observe24 (retire_base execute _ _ _ _ pc24 (by exact fetched)
      (decode24 s24 (e.platform.cpu s24 fr24).2) exec terminal) (.done _)

  have history : Fetched c.base s20 (linkTrace c) final := join step20 (join step22 step24)
  have frFinal : Frame p c final := frameReg fy24 .PC _ (by simp [maintained])
  refine ⟨final, history, rfl, frFinal, read_put _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp (disch := decide) only [final, y24, z24, s24, y22, z22, s22, y20, z20,
    stage, read_put, read_put_other, sp20, conn20]

/-- The timer prefix reaches the linked PTO entry with its explicit ABI arguments. -/
theorem prefix_equal : PrefixExpected := by
  intro p c e
  obtain ⟨a, pre, memA, frameA, pcA, spA, connA⟩ := saveFrame p c e
  obtain ⟨b, mid, memB, frameB, pcB, spB, connB⟩ := prepareWords p c e a frameA pcA spA connA memA
  obtain ⟨t, call, mem, frame, pc, ra, sp, conn, pkt, out⟩ := callLeaf p c e b frameB pcB spB connB
  exact ⟨t, join pre (join mid call), mem.trans memB, frame, pc, ra, sp, conn, pkt, out⟩

#print axioms Quic.PhaseStart.RISCV64.prefix_equal

end Quic.PhaseStart.RISCV64
