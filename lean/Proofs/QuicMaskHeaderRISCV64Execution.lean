import Proofs.QuicMaskHeaderRISCV64
import Proofs.QuicMaskHeaderReference

noncomputable section
namespace Quic.MaskHeader.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

/-- The integer register operands in the reached arithmetic instructions. -/
inductive ScalarReg where
  | x0 | x5 | x6 | x7 | x10 | x28
  deriving DecidableEq

def ScalarReg.index : ScalarReg → regidx
  | .x0 => .Regidx 0
  | .x5 => .Regidx 5
  | .x6 => .Regidx 6
  | .x7 => .Regidx 7
  | .x10 => .Regidx 10
  | .x28 => .Regidx 28

def ScalarReg.register : ScalarReg → Register
  | .x0 => .x5
  | .x5 => .x5
  | .x6 => .x6
  | .x7 => .x7
  | .x10 => .x10
  | .x28 => .x28

def ScalarReg.val (r : ScalarReg) (v : Address) : RegisterType r.register := by
  cases r <;> exact v

def ScalarReg.reads (s : RAMMachine) (r : ScalarReg) (value : Address) : Prop :=
  if r = .x0 then value = 0 else s.regs.get? r.register = some (r.val value)

def ScalarReg.write (s : RAMMachine) (r : ScalarReg) (value : Address) : RAMMachine :=
  if r = .x0 then s else put s r.register (r.val value)

private theorem ScalarReg.runRead (s : RAMMachine) (r : ScalarReg) (value : Address)
    (known : r.reads s value) : (rX_bits r.index).run s = .ok value s := by
  cases r
  · have z : value = 0 := known
    rw [z]
    rfl
  all_goals
    simp (config := {decide := true}) [ScalarReg.reads, ScalarReg.register, ScalarReg.val] at known
    simp [ScalarReg.index, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg]
    exact run_read _ _ _ known

private theorem ScalarReg.runWrite (s : RAMMachine) (r : ScalarReg) (value : Address) :
    (wX_bits r.index value).run s = .ok () (r.write s value) := by
  cases r <;> rfl

private def compareWord (a b : Address) : Address := if a < b then 1 else 0

private theorem sail_compare (a b : Address) :
    zero_extend (m := 64) (bool_to_bit (zopz0zI_u a b)) = compareWord a b := by
  by_cases h : a < b
  · have hh : (a.toNat < b.toNat) := h
    simp [compareWord, h, hh, zopz0zI_u, Sail.BitVec.toNatInt, bool_to_bit,
      zero_extend, Sail.BitVec.zeroExtend, bool_bit_forwards]
  · have hh : ¬a.toNat < b.toNat := h
    simp [compareWord, h, hh, zopz0zI_u, Sail.BitVec.toNatInt, bool_to_bit,
      zero_extend, Sail.BitVec.zeroExtend, bool_bit_forwards]

private def aluR (op : rop) (a b : Address) : Address :=
  match op with
  | .ADD => a + b
  | .SUB => a - b
  | .AND => a &&& b
  | .OR => a ||| b
  | .XOR => a ^^^ b
  | .SLL => a <<< (b.setWidth 6).toNat
  | .SRL => a >>> (b.setWidth 6).toNat
  | .SRA => shift_bits_right_arith a (b.setWidth 6)
  | .SLT => zero_extend (bool_to_bit (zopz0zI_s a b))
  | .SLTU => compareWord a b

private theorem runR (s : RAMMachine) (op : rop) (rs1 rs2 rd : ScalarReg) (a b : Address)
    (h1 : rs1.reads s a) (h2 : rs2.reads s b) :
    (execute_RTYPE rs2.index rs1.index rd.index op).run s =
      .ok (.Retire_Success ()) (rd.write s (aluR op a b)) := by
  have q1 := rs1.runRead s a h1
  have q2 := rs2.runRead s b h2
  cases op <;> simp only [execute_RTYPE, run_bind, q1, q2, run_pure,
    sail_compare, aluR, ScalarReg.runWrite] <;> rfl

private def aluI (op : iop) (a : Address) (imm : BitVec 12) : Address :=
  let b := imm.signExtend 64
  match op with
  | .ADDI => a + b
  | .ANDI => a &&& b
  | .ORI => a ||| b
  | .XORI => a ^^^ b
  | .SLTI => zero_extend (bool_to_bit (zopz0zI_s a b))
  | .SLTIU => compareWord a b

private theorem runI (s : RAMMachine) (op : iop) (rs rd : ScalarReg) (a : Address)
    (imm : BitVec 12) (h : rs.reads s a) :
    (execute_ITYPE imm rs.index rd.index op).run s =
      .ok (.Retire_Success ()) (rd.write s (aluI op a imm)) := by
  have q := rs.runRead s a h
  cases op <;> simp only [execute_ITYPE, run_bind, q, run_pure, sail_compare, aluI,
    ScalarReg.runWrite] <;> rfl

private def aluS (op : sop) (a : Address) (imm : BitVec 6) : Address :=
  match op with
  | .SLLI => a <<< imm.toNat
  | .SRLI => a >>> imm.toNat
  | .SRAI => shift_bits_right_arith a imm

private theorem immediateShiftCount (x : BitVec 6) :
    Sail.BitVec.extractLsb x ((fun a b => a - b) (↑LeanRV64D.Functions.log2_xlen) 1).toNat 0 = x :=
  BitVec.extractLsb'_eq_self

private theorem runS (s : RAMMachine) (op : sop) (rs rd : ScalarReg) (a : Address)
    (imm : BitVec 6) (h : rs.reads s a) :
    (execute_SHIFTIOP imm rs.index rd.index op).run s =
      .ok (.Retire_Success ()) (rd.write s (aluS op a imm)) := by
  have q := rs.runRead s a h
  have count : Sail.BitVec.extractLsb imm ((↑LeanRV64D.Functions.log2_xlen : Int) - 1).toNat 0 = imm :=
    immediateShiftCount imm
  cases op <;> simp only [execute_SHIFTIOP, run_bind, q, run_pure, aluS,
    ScalarReg.runWrite] <;> rw [count] <;> rfl

/-- Regular arithmetic forms and the compressed forms present in the image. -/
private inductive Alu where
  | r (op : rop) (src1 src2 dst : ScalarReg)
  | i (op : iop) (src dst : ScalarReg) (imm : BitVec 12)
  | shift (op : sop) (src dst : ScalarReg) (imm : BitVec 6)
  | cAddi (dst : ScalarReg) (imm : BitVec 6)
  | cLi (dst : ScalarReg) (imm : BitVec 6)
  | cSlli (dst : ScalarReg) (imm : BitVec 6)

private def Alu.ast : Alu → instruction
  | .r op a b d => .RTYPE (b.index, a.index, d.index, op)
  | .i op a d imm => .ITYPE (imm, a.index, d.index, op)
  | .shift op a d imm => .SHIFTIOP (imm, a.index, d.index, op)
  | .cAddi dst imm => .C_ADDI (imm, dst.index)
  | .cLi dst imm => .C_LI (imm, dst.index)
  | .cSlli dst imm => .C_SLLI (imm, dst.index)

private abbrev Site := Nat × Encoding × Alu

private def prepare : List Site :=
  [(8, .short 0x030e, .cSlli .x6 3),
   (10, .short 0x4385, .cLi .x7 1),
   (12, .long 0x006393b3, .r .SLL .x7 .x6 .x7),
   (16, .short 0x13fd, .cAddi .x7 (-1)),
   (18, .short 0x03a2, .cSlli .x7 8),
   (20, .long 0x0032de13, .shift .SRLI .x5 .x28 3),
   (24, .long 0x010e7e13, .i .ANDI .x28 .x28 16),
   (28, .long 0x01fe4e13, .i .XORI .x28 .x28 31),
   (32, .long 0x01c3e3b3, .r .OR .x7 .x28 .x7)]

private def combine : List Site :=
  [(40, .long 0x0063f3b3, .r .AND .x7 .x6 .x7),
   (44, .long 0x0072c2b3, .r .XOR .x5 .x7 .x5)]

private def finish : List Site := [(52, .short 0x4501, .cLi .x10 0)]

private def Site.decoded (site : Site) : Nat × Encoding × instruction :=
  (site.1, site.2.1, site.2.2.ast)

private def Alu.supported : Alu → Bool
  | .r .ADD _ _ _ | .r .SUB _ _ _ | .r .SLT _ _ _ | .r .SLTU _ _ _
  | .r .SRA _ _ _ | .r .SRL _ _ _ => false
  | .i .ADDI _ _ _ | .i .SLTIU _ _ _ | .i .ORI _ _ _ | .i .SLTI _ _ _ | .shift .SLLI _ _ _ | .shift .SRAI _ _ _ => false
  | _ => true

private structure Effect where
  src1 : ScalarReg
  src2 : ScalarReg
  dst : ScalarReg
  value : Address → Address → Address

private def Alu.effect : Alu → Effect
  | .r op a b d => ⟨a, b, d, aluR op⟩
  | .i op a d imm => ⟨a, .x0, d, fun a _ => aluI op a imm⟩
  | .shift op a d imm => ⟨a, .x0, d, fun a _ => aluS op a imm⟩
  | .cAddi d imm => ⟨d, .x0, d, fun a _ => aluI .ADDI a (imm.signExtend 12)⟩
  | .cLi d imm => ⟨.x0, .x0, d, fun a _ => aluI .ADDI a (imm.signExtend 12)⟩
  | .cSlli d imm => ⟨d, .x0, d, fun a _ => aluS .SLLI a imm⟩

private theorem Alu.execute (s : RAMMachine) (alu : Alu) (a b : Address)
    (supported : alu.supported = true)
    (ha : alu.effect.src1.reads s a) (hb : alu.effect.src2.reads s b) :
    (executeSite alu.ast).run s =
      .ok (.Retire_Success ()) (alu.effect.dst.write s (alu.effect.value a b)) := by
  cases alu with
  | r op rs1 rs2 rd =>
    cases op <;> first
    | (simp [Alu.supported] at supported; done)
    | simp only [Alu.ast, Alu.effect, executeSite]
      exact runR s _ rs1 rs2 rd a b ha hb
  | i op rs rd imm =>
    cases op <;> first
    | (simp [Alu.supported] at supported; done)
    | simp only [Alu.ast, Alu.effect, executeSite]
      exact runI s _ rs rd a imm ha
  | shift op rs rd imm =>
    cases op <;> first
    | (simp [Alu.supported] at supported; done)
    | simp only [Alu.ast, Alu.effect, executeSite]
      exact runS s _ rs rd a imm ha
  | cAddi d i => exact runI s .ADDI d d a (i.signExtend 12) ha
  | cLi d i => exact runI s .ADDI .x0 d a (i.signExtend 12) ha
  | cSlli d i => exact runS s .SLLI d d a i ha

private theorem Alu.noAccess (alu : Alu) (pc : Address) (s : RAMMachine) :
    (observe pc alu.ast).run s = .ok (pc, none, none) s := by
  cases alu <;> rfl

private abbrev RegisterImage := ScalarReg → Option Address

private def agrees (s : RAMMachine) (image : RegisterImage) : Prop :=
  ∀ r v, image r = some v → r.reads s v

private def update (image : RegisterImage) (reg : ScalarReg) (v : Address) : RegisterImage :=
  fun r => if r = reg ∧ r ≠ .x0 then some v else image r

private def Alu.step (op : Alu) (image : RegisterImage) : Option RegisterImage := do
  let lhs ← image op.effect.src1
  let rhs ← image op.effect.src2
  pure (update image op.effect.dst (op.effect.value lhs rhs))

private def eval : List Site → RegisterImage → Option RegisterImage
  | [], image => some image
  | site :: tail, image => do
    let new ← site.2.2.step image
    eval tail new

private theorem registerInjective {a b : ScalarReg} (ha : a ≠ .x0) (hb : b ≠ .x0)
    (eq : a.register = b.register) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction | cases eq

private theorem writeAgrees (s : RAMMachine) (image : RegisterImage) (h : agrees s image)
    (d : ScalarReg) (v : Address) :
    agrees (d.write s v) (update image d v) := by
  intro r value rValue
  by_cases isZero : r = .x0
  · subst r
    have old : image .x0 = some value := by simpa [update] using rValue
    have hr := h .x0 value old
    exact hr
  by_cases destZero : d = .x0
  · subst d
    simpa [update, ScalarReg.write, isZero] using h r value (by simpa [update, isZero] using rValue)
  by_cases same : r = d
  · subst r
    have eq : v = value := by simpa [update, isZero] using rValue
    subst value
    simp only [ScalarReg.write, destZero, if_false, ScalarReg.reads, read_put]
  · have different : r.register ≠ d.register := fun eq => same (registerInjective isZero destZero eq)
    have old := h r value (by simpa [update, same] using rValue)
    simpa only [ScalarReg.write, destZero, ScalarReg.reads, isZero, if_false, read_put_other _ _ _ _ different]
      using old

private def regImage (state rhs : Address) (ready : Option Address) (pointer : Address) : RegisterImage
  | .x0 => some 0
  | .x5 => some state
  | .x6 => some rhs
  | .x7 => ready
  | .x10 => some pointer
  | _ => none

private def layout (last : Nat) : Nat → List Site → Bool
  | off, [] => off == last
  | off, site :: rest => off == site.1 && layout last (off + site.2.1.width) rest

private def bodyTrace (c : Context) (body : List Site) : List Event :=
  body.map fun site => (c.base + BitVec.ofNat 64 site.1, none, none)

private theorem writeNextPC (r : ScalarReg) (s : RAMMachine) (v : Address) :
    (r.write s v).regs.get? .nextPC = s.regs.get? .nextPC := by
  cases r <;> simp (config := {decide := true}) [ScalarReg.write, ScalarReg.register, read_put_other]

private theorem writeFrame (c : Context) (s : RAMMachine) (frame : frames c s)
    (r : ScalarReg) (v : Address) : frames c (r.write s v) := by
  cases r <;> simp (config := {decide := true}) [ScalarReg.write, ScalarReg.register]
  all_goals first
    | exact frame
    | exact framePut c frame _ _ (by simp [modifiedRegister])

private theorem writeMem (r : ScalarReg) (s : RAMMachine) (v : Address) :
    (r.write s v).mem = s.mem := by
  cases r <;> rfl

private theorem stageReads (s : RAMMachine) (r : ScalarReg) (v : Address)
    (known : r.reads s v) (pc : Address) :
    r.reads (put s .nextPC pc) v :=
  by
    cases r <;> simp (config := {decide := true}) [ScalarReg.reads, ScalarReg.register,
      ScalarReg.val, read_put_other] at known ⊢ <;> exact known

private theorem tickReads (s : RAMMachine) (r : ScalarReg) (v : Address)
    (known : r.reads s v) (pc : Address) :
    r.reads (put s .PC pc) v :=
  by
    cases r <;> simp (config := {decide := true}) [ScalarReg.reads, ScalarReg.register,
      ScalarReg.val, read_put_other] at known ⊢ <;> exact known

/-- Components of the Sail state untouched by the integer instructions and ordinary RAM store. -/
def ambientState (s : RAMMachine) := (s.tags, s.sailOutput, s.cycleCount, s.choiceState)

private theorem writeAmbient (r : ScalarReg) (s : RAMMachine) (v : Address) :
    ambientState (r.write s v) = ambientState s := by cases r <;> rfl

private theorem execProgram (c : Context) (entry : Entry c)
    (s : RAMMachine) (first last : Nat) (body : List Site)
    (layoutOk : layout last first body = true)
    (supported : body.all (fun site => site.2.2.supported) = true)
    (members : ∀ site ∈ body, site.decoded ∈ decodedSites)
    (pc : s.regs.get? .PC = some (c.base + BitVec.ofNat 64 first))
    (frame : frames c s) (image result : RegisterImage)
    (ag : agrees s image) (evaluated : eval body image = some result) :
    ∃ after, FetchedPath s (bodyTrace c body) after ∧ after.mem = s.mem ∧
      frames c after ∧ after.regs.get? .PC = some (c.base + BitVec.ofNat 64 last) ∧ agrees after result ∧
      ambientState after = ambientState s := by
  induction body generalizing first s image with
  | nil =>
    have endPC : first = last := beq_iff_eq.mp layoutOk
    have eq : image = result := Option.some.inj evaluated
    refine ⟨s, .done _, rfl, frame, ?_, eq ▸ ag, rfl⟩
    simpa only [endPC] using pc
  | cons site tail ih =>
    obtain ⟨siteOffset, code, alu⟩ := site
    have lay := Bool.and_eq_true_iff.mp layoutOk
    have offEq : first = siteOffset := beq_iff_eq.mp lay.1
    subst first
    have tailLayout : layout last (siteOffset + code.width) tail = true := lay.2
    have headSupports : alu.supported = true :=
      List.all_eq_true.mp supported _ (List.mem_cons_self ..)
    have tailSupports : tail.all (fun site => site.2.2.supported) = true :=
      List.all_eq_true.mpr fun a ha => List.all_eq_true.mp supported a (List.mem_cons_of_mem _ ha)
    have occurrence : (siteOffset, code, alu.ast) ∈ decodedSites :=
      members (siteOffset, code, alu) (List.mem_cons_self ..)
    have tailMembers : ∀ x ∈ tail, x.decoded ∈ decodedSites :=
      fun x hx => members x (List.mem_cons_of_mem _ hx)
    cases ha : image alu.effect.src1 with
    | none =>
      simp [eval, Alu.step, ha] at evaluated
    | some a =>
      cases hb : image alu.effect.src2 with
      | none =>
        simp [eval, Alu.step, ha, hb] at evaluated
      | some b =>
        let next := c.base + BitVec.ofNat 64 (siteOffset + code.width)
        have sequential : c.base + BitVec.ofNat 64 siteOffset + BitVec.ofNat 64 code.width = next := by
          simp only [next, BitVec.add_assoc, BitVec.ofNat_add]
        let stage := put s .nextPC next
        let value := alu.effect.value a b
        let changed := alu.effect.dst.write stage value
        let nextState := put changed .PC next
        have stageFrame : frames c stage := framePut c frame .nextPC next (by simp [modifiedRegister])
        have afterFrame : frames c nextState :=
          framePut c (writeFrame c stage stageFrame _ value) .PC next (by simp [modifiedRegister])
        have left := stageReads s _ a (ag _ a ha) next
        have right := stageReads s _ b (ag _ b hb) next
        have effect := Alu.execute stage alu a b headSupports left right
        have chosen : changed.regs.get? .nextPC = some next :=
          (writeNextPC _ stage value).trans (read_put s .nextPC next)
        have observed := alu.noAccess (c.base + BitVec.ofNat 64 siteOffset) s
        have retired := retireAt c entry frame siteOffset code alu.ast occurrence pc _ observed
          (by rw [sequential]; exact effect) next chosen
        have agStage : agrees stage image := fun r v hv => stageReads s r v (ag r v hv) next
        have agreeNext : agrees nextState (update image alu.effect.dst value) :=
          fun r v hv => tickReads changed r v (writeAgrees stage image agStage _ value r v hv) next
        have advance : eval tail (update image alu.effect.dst value) = some result := by
          simpa [eval, Alu.step, ha, hb, value] using evaluated
        obtain ⟨after, trace, mem, fr, stop, agreeAfter, env⟩ := ih nextState _ tailLayout tailSupports
          tailMembers (read_put changed .PC next) afterFrame _ agreeNext advance
        exact ⟨after, .step retired trace, mem.trans (writeMem _ stage value), fr, stop, agreeAfter,
          env.trans (writeAmbient _ stage value)⟩

private theorem update_same (image : RegisterImage) (d : ScalarReg) (v : Address)
    (hn : d ≠ .x0) : update image d v d = some v := by simp [update, hn]

private theorem update_other (image : RegisterImage) (r d : ScalarReg) (v : Address)
    (hn : r ≠ d) : update image d v r = image r := by simp [update, hn]

private theorem patchFrame (c : Context) (entry : Entry c) {s : RAMMachine}
    (frame : frames c s) (value : Address) :
    frames c (patchWord s c.physical value) := by
  refine ⟨frame.1, ?_⟩
  intro address inFootprint
  have outside : ∀ i, i < 8 → address ≠ (c.physical + BitVec.ofNat 64 i).toNat := by
    intro i hi eq
    apply entry.physicalOutput i hi
    exact eq ▸ inFootprint
  exact (patchWord_outside s c.physical value address outside).trans (frame.2 address inFootprint)

private theorem patchCongr (s t : RAMMachine) (same : s.mem = t.mem) (p w : Address) :
    (patchWord s p w).mem = (patchWord t p w).mem := by
  have fold (is : List Nat) (s t : RAMMachine) (same : s.mem = t.mem) :
      (is.foldl (fun state i => patchRAM state (p + BitVec.ofNat 64 i)
        ((w >>> (8 * i)).setWidth 8)) s).mem =
      (is.foldl (fun state i => patchRAM state (p + BitVec.ofNat 64 i)
        ((w >>> (8 * i)).setWidth 8)) t).mem := by
    induction is generalizing s t with
    | nil => exact same
    | cons i rest ih =>
      simp only [List.foldl_cons]
      apply ih
      simp [patchRAM, same]
  exact fold _ s t same

private theorem agreesInputs (s : RAMMachine) (a b : Address) (w : Option Address) (pointer : Address)
    (hp : s.regs.get? .x10 = some pointer)
    (ha : s.regs.get? .x5 = some a) (hb : s.regs.get? .x6 = some b)
    (hw : ∀ v, w = some v → s.regs.get? .x7 = some v) : agrees s (regImage a b w pointer) := by
  intro reg value known
  cases reg <;> simp [regImage] at known
  all_goals first | exact hw _ known | (rw [← known]; first | rfl | exact ha | exact hb | exact hp)

private def selectionWord (state width : Address) : Address :=
  (((1#64 <<< ((width <<< (3 : Nat)).setWidth 6).toNat) + (-1#64)) <<< (8 : Nat)) |||
    (((state >>> (3 : Nat)) &&& 16) ^^^ 31)

set_option maxRecDepth 120000 in
private theorem prepareResult (state width pointer : Address) :
    ∃ regs, eval prepare (regImage state width none pointer) = some regs ∧
      regs .x5 = some state ∧ regs .x7 = some (selectionWord state width) ∧ regs .x10 = some pointer := by
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  all_goals
    simp (config := {decide := true}) only [↓update_same, ↓update_other, ↓regImage,
      ↓Alu.effect, ↓aluR, ↓aluI, ↓aluS, selectionWord] <;> rfl

private theorem combineResult (state mask selector pointer : Address) :
    ∃ regs, eval combine (regImage state mask (some selector) pointer) = some regs ∧
      regs .x5 = some (state ^^^ (mask &&& selector)) ∧ regs .x10 = some pointer := by
  refine ⟨_, rfl, ?_, ?_⟩
  all_goals simp (config := {decide := true}) only [↓update_same, ↓update_other, ↓regImage,
    ↓Alu.effect, ↓aluR] <;> first | rfl | (congr 2 <;> rw [BitVec.and_comm]) | bv_decide

private def zeroImage : RegisterImage
  | .x0 => some 0
  | _ => none

private theorem agreesZero (s : RAMMachine) : agrees s zeroImage := by
  intro r v h
  cases r <;> simp [zeroImage] at h
  exact h.symm

private theorem finishedZero : ∃ regs, eval finish zeroImage = some regs ∧
    regs .x10 = some 0 := by exact ⟨_, rfl, rfl⟩

private theorem selected (state width mask : Address) (valid : ValidWidth width) :
    state ^^^ (mask &&& selectionWord state width) = referenceWord state width mask := by
  rw [reference_eq_packedMask _ _ _ valid]
  rcases valid with h | h | h | h <;> subst width <;> rfl

private theorem prepareMembers : ∀ site ∈ prepare, site.decoded ∈ decodedSites := by
  intro site h
  have mem := List.mem_map_of_mem (f := Site.decoded) h
  change site.decoded ∈ (decodedSites.drop 2).take 9 at mem
  exact List.mem_of_mem_drop (List.mem_of_mem_take mem)

private theorem combineMembers : ∀ site ∈ combine, site.decoded ∈ decodedSites := by
  intro site h
  have mem := List.mem_map_of_mem (f := Site.decoded) h
  change site.decoded ∈ (decodedSites.drop 12).take 2 at mem
  exact List.mem_of_mem_drop (List.mem_of_mem_take mem)

private theorem finishMembers : ∀ site ∈ finish, site.decoded ∈ decodedSites := by
  intro site h
  have mem := List.mem_map_of_mem (f := Site.decoded) h
  change site.decoded ∈ (decodedSites.drop 15).take 1 at mem
  exact List.mem_of_mem_drop (List.mem_of_mem_take mem)

private theorem traceParts (c : Context) :
    [(c.base + 0#64, some (c.window, 8), none), (c.base + 4#64, some (c.width, 8), none)] ++
      bodyTrace c prepare ++ [(c.base + 36#64, some (c.mask, 8), none)] ++
      bodyTrace c combine ++ [(c.base + 48#64, none, some (c.window, 8))] ++
      bodyTrace c finish ++ [(c.base + 54#64, none, none)] = fixedTrace c := by
  rfl

set_option maxRecDepth 180000 in
set_option maxHeartbeats 16000000 in
theorem contractAmbient : ∀ c, Entry c →
    ∃ s, (run sites.length).run c.initial = .ok (some (fixedTrace c)) s ∧
      s.mem = (patchWord c.initial c.physical (resultWord c)).mem ∧
      NormalReturn c s ∧ ambientState s = ambientState c.initial := by
  intro c e
  let a := mappedBytes c.mapping c.window 8
  let b := mappedBytes c.mapping c.width 8
  let d := mappedBytes c.mapping c.mask 8
  let loadedA := advanceWord c.initial (c.base + 4#64) .x5 a
  let loadedB := advanceWord loadedA (c.base + 8#64) .x6 b
  have initialFrame : frames c c.initial := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have frameA : frames c loadedA := frameAdvance c initialFrame _ _ _ (by simp [modifiedRegister])
  have frameB : frames c loadedB := frameAdvance c frameA _ _ _ (by simp [modifiedRegister])
  have runA := load10 c e initialFrame (by simpa using e.pc) e.windowReg
  have runB := load11 c e frameA (advancePC _ _ _ _)
    ((advanceOther _ _ .x5 .x11 _ (by decide) (by decide) (by decide)).trans e.widthReg)
  have startValues : agrees loadedB (regImage a b none c.window) := by
    apply agreesInputs
    · exact (advanceOther _ _ .x6 .x10 _ (by decide) (by decide) (by decide)).trans
        ((advanceOther _ _ .x5 .x10 _ (by decide) (by decide) (by decide)).trans e.windowReg)
    · exact (advanceOther _ _ .x6 .x5 _ (by decide) (by decide) (by decide)).trans
        ((read_put_other _ .PC .x5 _ (by decide)).trans (read_put _ .x5 _))
    · exact (read_put_other _ .PC .x6 _ (by decide)).trans (read_put _ .x6 _)
    · intro _ h
      contradiction
  obtain ⟨prepared, preparedEval, preparedState, preparedWord, preparedPtr⟩ := prepareResult a b c.window
  obtain ⟨beforeMask, prepPath, prepMem, prepFrame, maskPC, prepValues, prepEnv⟩ :=
    execProgram c e loadedB 8 36 prepare (by decide) (by decide) prepareMembers
      (advancePC _ _ _ _) frameB _ prepared startValues preparedEval
  have prepA : beforeMask.regs.get? .x5 = some a := prepValues .x5 a preparedState
  have prepW : beforeMask.regs.get? .x7 = some (selectionWord a b) :=
    prepValues .x7 _ preparedWord
  let masked := advanceWord beforeMask (c.base + 40#64) .x6 d
  have runMask := load12 c e prepFrame maskPC
    ((prepFrame.1 .x12 (by simp [modifiedRegister])).trans e.maskReg)
  have maskFrame : frames c masked := frameAdvance c prepFrame _ _ _ (by simp [modifiedRegister])
  have maskValues : agrees masked (regImage a d (some (selectionWord a b)) c.window) := by
    apply agreesInputs
    · exact (advanceOther _ _ .x6 .x10 _ (by decide) (by decide) (by decide)).trans
        (prepValues .x10 _ preparedPtr)
    · exact (advanceOther _ _ .x6 .x5 _ (by decide) (by decide) (by decide)).trans prepA
    · exact (read_put_other _ .PC .x6 _ (by decide)).trans (read_put _ .x6 _)
    · intro v eq
      cases eq
      exact (advanceOther _ _ .x6 .x7 _ (by decide) (by decide) (by decide)).trans prepW
  obtain ⟨combined, combinedEval, combinedWord, combinedPtr⟩ := combineResult a d (selectionWord a b) c.window
  obtain ⟨beforeStore, combinePath, combineMem, combineFrame, storePC, combinedValues, combinedEnv⟩ :=
    execProgram c e masked 40 48 combine (by decide) (by decide) combineMembers
      (advancePC _ _ _ _) maskFrame _ combined maskValues combinedEval
  have resultKnown : beforeStore.regs.get? .x5 = some (resultWord c) := by
    have got : beforeStore.regs.get? .x5 = some (a ^^^ (d &&& selectionWord a b)) :=
      combinedValues .x5 _ combinedWord
    rw [selected a b d e.widthValid] at got
    exact got
  have pointer : beforeStore.regs.get? .x10 = some c.window :=
    combinedValues .x10 _ combinedPtr
  let stagedStore := put beforeStore .nextPC (c.base + 52#64)
  let patched := patchWord stagedStore c.physical (resultWord c)
  let stored := put patched .PC (c.base + 52#64)
  have storeFrame : frames c stored :=
    framePut c (patchFrame c e (framePut c combineFrame .nextPC _ (by simp [modifiedRegister])) _)
      .PC _ (by simp [modifiedRegister])
  have wrote := storeStep c e combineFrame storePC (resultWord c) resultKnown pointer
  obtain ⟨zeroRegs, zeroEval, zeroValue⟩ := finishedZero
  obtain ⟨beforeRet, finishPath, finishMem, finishFrame, retPC, finishValues, finishEnv⟩ :=
    execProgram c e stored 52 54 finish (by decide) (by decide) finishMembers
      (read_put patched .PC _) storeFrame _ zeroRegs (agreesZero stored) zeroEval
  have ret := returnStep c e finishFrame retPC
  let after := put (put (put beforeRet .nextPC (c.base + 54#64 + 2#64)) .nextPC c.target) .PC c.target
  have doneFrame : frames c after :=
    framePut c (framePut c (framePut c finishFrame .nextPC _ (by simp [modifiedRegister]))
      .nextPC c.target (by simp [modifiedRegister])) .PC c.target (by simp [modifiedRegister])
  have head : FetchedPath c.initial
      [(c.base + 0#64, some (c.window, 8), none), (c.base + 4#64, some (c.width, 8), none)] loadedB :=
    .step runA (.step runB (.done _))
  have middle : FetchedPath beforeMask [(c.base + 36#64, some (c.mask, 8), none)] masked :=
    .step runMask (.done _)
  have storePath : FetchedPath beforeStore [(c.base + 48#64, none, some (c.window, 8))] stored :=
    .step wrote (.done _)
  have retPath : FetchedPath beforeRet [(c.base + 54#64, none, none)] after :=
    .step ret (.done _)
  have path := FetchedPath.append (FetchedPath.append (head.append prepPath |>.append middle |>.append combinePath |>.append storePath) finishPath) retPath
  rw [traceParts] at path
  have len : (fixedTrace c).length = sites.length := by simp [fixedTrace]
  have runEq := path.execute
  rw [len] at runEq
  refine ⟨after, runEq, ?_, ⟨read_put _ _ _, ?_, doneFrame⟩, ?_⟩
  · change beforeRet.mem = _
    rw [finishMem]
    exact patchCongr stagedStore c.initial (combineMem.trans prepMem) c.physical (resultWord c)
  · have zero : beforeRet.regs.get? .x10 = some 0 := finishValues .x10 0 zeroValue
    exact (read_put_other _ .PC .x10 _ (by decide)).trans
      ((read_put_other _ .nextPC .x10 _ (by decide)).trans
        ((read_put_other _ .nextPC .x10 _ (by decide)).trans zero))

  · exact finishEnv.trans (combinedEnv.trans prepEnv)

theorem contract : Contract := by
  intro c e
  obtain ⟨s, exec, mem, done, _⟩ := contractAmbient c e
  exact ⟨s, exec, mem, done⟩

theorem equal : Expected := ⟨contract, publicTrace_of_contract contract⟩

end Quic.MaskHeader.RISCV64
