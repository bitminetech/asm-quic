import Proofs.QuicPNDecodeRISCV64Fixed
import Proofs.QuicPNDecodeRISCV64Arithmetic

noncomputable section
namespace Quic.PNDecode.RISCV64Fixed

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

/-- The integer register operands in the reached arithmetic instructions. -/
inductive ScalarReg where
  | x0 | x5 | x6 | x7 | x10 | x11 | x12 | x14 | x15 | x16 | x17 | x28 | x29 | x30
  deriving DecidableEq

def ScalarReg.index : ScalarReg → regidx
  | .x0 => .Regidx 0
  | .x5 => .Regidx 5
  | .x6 => .Regidx 6
  | .x7 => .Regidx 7
  | .x10 => .Regidx 10
  | .x11 => .Regidx 11
  | .x12 => .Regidx 12
  | .x14 => .Regidx 14
  | .x15 => .Regidx 15
  | .x16 => .Regidx 16
  | .x17 => .Regidx 17
  | .x28 => .Regidx 28
  | .x29 => .Regidx 29
  | .x30 => .Regidx 30

def ScalarReg.register : ScalarReg → Register
  | .x0 => .x5
  | .x5 => .x5
  | .x6 => .x6
  | .x7 => .x7
  | .x10 => .x10
  | .x11 => .x11
  | .x12 => .x12
  | .x14 => .x14
  | .x15 => .x15
  | .x16 => .x16
  | .x17 => .x17
  | .x28 => .x28
  | .x29 => .x29
  | .x30 => .x30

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
  | cAndi14 | cAddi12 | cLi5 | cSlli5 | cLi14
  | cAdd16 (src : ScalarReg)

private def Alu.ast : Alu → instruction
  | .r op a b d => .RTYPE (b.index, a.index, d.index, op)
  | .i op a d imm => .ITYPE (imm, a.index, d.index, op)
  | .shift op a d imm => .SHIFTIOP (imm, a.index, d.index, op)
  | .cAndi14 => .C_ANDI ((-25), .Cregidx 6)
  | .cAddi12 => .C_ADDI (1, .Regidx 12)
  | .cLi5 => .C_LI (1, .Regidx 5)
  | .cSlli5 => .C_SLLI (62, .Regidx 5)
  | .cLi14 => .C_LI (1, .Regidx 14)
  | .cAdd16 a => .C_ADD (.Regidx 16, a.index)

private abbrev Site := Nat × Encoding × Alu

private def program : List Site :=
  [(6, .long 0xff858713, .i .ADDI .x11 .x14 (-8)),
   (10, .short 0x9b1d, .cAndi14),
   (12, .long 0x00e03333, .r .SLTU .x0 .x14 .x6),
   (16, .short 0x0605, .cAddi12),
   (18, .short 0x4285, .cLi5),
   (20, .short 0x12fa, .cSlli5),
   (22, .long 0x00c2b733, .r .SLTU .x5 .x12 .x14),
   (26, .long 0x00e36333, .r .OR .x6 .x14 .x6),
   (30, .short 0x4705, .cLi14),
   (32, .long 0x00b71733, .r .SLL .x14 .x11 .x14),
   (36, .long 0x00e533b3, .r .SLTU .x10 .x14 .x7),
   (40, .long 0x00175793, .shift .SRLI .x14 .x15 1),
   (44, .long 0x00b65833, .r .SRL .x12 .x11 .x16),
   (48, .long 0x00b81833, .r .SLL .x16 .x11 .x16),
   (52, .short 0x982a, .cAdd16 .x10),
   (54, .long 0x00f808b3, .r .ADD .x16 .x15 .x17),
   (58, .long 0x01163e33, .r .SLTU .x12 .x17 .x28),
   (62, .long 0x001e4e13, .i .XORI .x28 .x28 1),
   (66, .long 0x40e288b3, .r .SUB .x5 .x14 .x17),
   (70, .long 0x01183eb3, .r .SLTU .x16 .x17 .x29),
   (74, .long 0x01de7e33, .r .AND .x28 .x29 .x28),
   (78, .long 0x00f608b3, .r .ADD .x12 .x15 .x17),
   (82, .long 0x0108beb3, .r .SLTU .x17 .x16 .x29),
   (86, .long 0x00e83f33, .r .SLTU .x16 .x14 .x30),
   (90, .long 0x01cf6f33, .r .OR .x30 .x28 .x30),
   (94, .long 0x001f4f13, .i .XORI .x30 .x30 1),
   (98, .long 0x01eefeb3, .r .AND .x29 .x30 .x29),
   (102, .long 0x41c00e33, .r .SUB .x0 .x28 .x28),
   (106, .long 0x41d00eb3, .r .SUB .x0 .x29 .x29),
   (110, .long 0x01c77e33, .r .AND .x14 .x28 .x28),
   (114, .long 0x01d77eb3, .r .AND .x14 .x29 .x29),
   (118, .short 0x9872, .cAdd16 .x28),
   (120, .long 0x41d80833, .r .SUB .x16 .x29 .x16),
   (124, .long 0x005838b3, .r .SLTU .x16 .x5 .x17),
   (128, .long 0x0078f8b3, .r .AND .x17 .x7 .x17),
   (132, .long 0x0018c893, .i .XORI .x17 .x17 1),
   (136, .long 0x411008b3, .r .SUB .x0 .x17 .x17),
   (140, .long 0x0038f893, .i .ANDI .x17 .x17 3),
   (144, .long 0x40600333, .r .SUB .x0 .x6 .x6),
   (148, .long 0xfff34513, .i .XORI .x6 .x10 (-1)),
   (152, .long 0x00a8f8b3, .r .AND .x17 .x10 .x17),
   (156, .long 0x00237513, .i .ANDI .x6 .x10 2),
   (160, .long 0x01156533, .r .OR .x10 .x17 .x10),
   (164, .long 0x00153893, .i .SLTIU .x10 .x17 1),
   (168, .long 0x411008b3, .r .SUB .x0 .x17 .x17),
   (172, .long 0x01187833, .r .AND .x16 .x17 .x16)]

private def Site.decoded (site : Site) : Nat × Encoding × instruction :=
  (site.1, site.2.1, site.2.2.ast)

private theorem program_in_image : program.map Site.decoded = (decodedSites.drop 3).take 46 := by
  rfl

private def Alu.supported : Alu → Bool
  | .r .SLT _ _ _ | .r .SRA _ _ _ | .r .XOR _ _ _ => false
  | .i .ORI _ _ _ | .i .SLTI _ _ _ | .shift .SLLI _ _ _ | .shift .SRAI _ _ _ => false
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
  | .cAndi14 => ⟨.x14, .x0, .x14, fun a _ => aluI .ANDI a (-25)⟩
  | .cAddi12 => ⟨.x12, .x0, .x12, fun a _ => aluI .ADDI a 1⟩
  | .cLi5 => ⟨.x0, .x0, .x5, fun a _ => aluI .ADDI a 1⟩
  | .cSlli5 => ⟨.x5, .x0, .x5, fun a _ => aluS .SLLI a 62⟩
  | .cLi14 => ⟨.x0, .x0, .x14, fun a _ => aluI .ADDI a 1⟩
  | .cAdd16 src => ⟨.x16, src, .x16, aluR .ADD⟩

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
  | cAndi14 => exact runI s .ANDI .x14 .x14 a (-25) ha
  | cAddi12 => exact runI s .ADDI .x12 .x12 a 1 ha
  | cLi5 => exact runI s .ADDI .x0 .x5 a 1 ha
  | cSlli5 => exact runS s .SLLI .x5 .x5 a 62 ha
  | cLi14 => exact runI s .ADDI .x0 .x14 a 1 ha
  | cAdd16 src => exact runR s .ADD .x16 src .x16 a b ha hb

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

private def initialImage (truncated bits largest : Address) : RegisterImage
  | .x0 => some 0
  | .x10 => some truncated
  | .x11 => some bits
  | .x12 => some largest
  | _ => none

private def layout : Nat → List Site → Bool
  | off, [] => off == 176
  | off, site :: rest => off == site.1 && layout (off + site.2.1.width) rest

private def bodyTrace (c : Context) (body : List Site) : List Event :=
  body.map fun site => (c.base + BitVec.ofNat 64 site.1, none, none)

private theorem mem_slice {site : Nat × Encoding × instruction}
    (known : site ∈ (decodedSites.drop 3).take 46) : site ∈ decodedSites :=
  List.mem_of_mem_drop (List.mem_of_mem_take known)

private theorem validProgram :
    layout 6 program = true ∧ program.all (fun site => site.2.2.supported) = true := by
  decide +kernel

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

private theorem execProgram (c : Context) (entry : Entry c)
    (s : RAMMachine) (first : Nat) (body : List Site)
    (layoutOk : layout first body = true)
    (supported : body.all (fun site => site.2.2.supported) = true)
    (members : ∀ site ∈ body, site.decoded ∈ decodedSites)
    (pc : s.regs.get? .PC = some (c.base + BitVec.ofNat 64 first))
    (frame : frames c s) (image result : RegisterImage)
    (ag : agrees s image) (evaluated : eval body image = some result) :
    ∃ after, FetchedPath s (bodyTrace c body) after ∧ after.mem = s.mem ∧
      frames c after ∧ after.regs.get? .PC = some (c.base + 176#64) ∧ agrees after result := by
  induction body generalizing first s image with
  | nil =>
    have endPC : first = 176 := beq_iff_eq.mp layoutOk
    have eq : image = result := Option.some.inj evaluated
    refine ⟨s, .done _, rfl, frame, ?_, eq ▸ ag⟩
    simpa only [endPC] using pc
  | cons site tail ih =>
    obtain ⟨siteOffset, code, alu⟩ := site
    have lay := Bool.and_eq_true_iff.mp layoutOk
    have offEq : first = siteOffset := beq_iff_eq.mp lay.1
    subst first
    have tailLayout : layout (siteOffset + code.width) tail = true := lay.2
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
        obtain ⟨after, trace, mem, fr, stop, agreeAfter⟩ := ih nextState _ tailLayout tailSupports
          tailMembers (read_put changed .PC next) afterFrame _ agreeNext advance
        exact ⟨after, .step retired trace, mem.trans (writeMem _ stage value), fr, stop, agreeAfter⟩

private theorem initialAgrees (s : RAMMachine) (a b d : Address)
    (ha : s.regs.get? .x10 = some a) (hb : s.regs.get? .x11 = some b)
    (hd : s.regs.get? .x12 = some d) : agrees s (initialImage a b d) := by
  intro reg value known
  cases reg <;> simp [initialImage] at known
  all_goals
    rw [← known]
    first | rfl | exact ha | exact hb | exact hd

private theorem update_same (image : RegisterImage) (d : ScalarReg) (v : Address)
    (hn : d ≠ .x0) : update image d v d = some v := by simp [update, hn]

private theorem update_other (image : RegisterImage) (r d : ScalarReg) (v : Address)
    (hn : r ≠ d) : update image d v r = image r := by simp [update, hn]

set_option maxRecDepth 150000 in
set_option maxHeartbeats 8000000 in
private theorem bodyResult (a b d : Address) :
    ∃ regs, eval program (initialImage a b d) = some regs ∧
      regs .x10 = some (arithmeticWords a b d).1 ∧ regs .x16 = some (arithmeticWords a b d).2 := by
  refine ⟨_, rfl, ?_, ?_⟩
  all_goals
    simp (config := {decide := true}) only [↓update_same, ↓update_other,
      ↓Alu.effect, ↓aluR, ↓aluI, ↓aluS, ↓compareWord, arithmeticWords] <;> rfl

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

private def loadTrace (c : Context) : List Event :=
  [(c.base, some (c.truncated, 8), none),
   (c.base + 2#64, some (c.bits, 8), none),
   (c.base + 4#64, some (c.largest, 8), none)]

private def exitTrace (c : Context) : List Event :=
  [(c.base + 176#64, none, some (c.output, 8)), (c.base + 180#64, none, none)]

private theorem traceParts (c : Context) :
    loadTrace c ++ (bodyTrace c program ++ exitTrace c) = fixedTrace c := by
  have baseZero : c.base + BitVec.ofNat 64 0 = c.base := BitVec.add_zero _
  simp only [loadTrace, bodyTrace, exitTrace, fixedTrace, sites, program, decodedSites, List.map_cons,
    List.map_nil, List.cons_append, List.nil_append, baseZero]
  rfl

theorem contract : Contract := by
  intro c entry
  let a := mappedBytes c.mapping c.truncated 8
  let b := mappedBytes c.mapping c.bits 8
  let d := mappedBytes c.mapping c.largest 8
  obtain ⟨start, loaded, preFrame, preMem, prePC, truncateReg, widthReg, largestReg⟩ :=
    fetchedInputs c entry
  obtain ⟨regs, computed, status, result⟩ := bodyResult a b d
  have atSite : ∀ site ∈ program, site.decoded ∈ decodedSites := by
    intro site known
    have found := List.mem_map_of_mem (f := Site.decoded) known
    rw [program_in_image] at found
    exact mem_slice found
  obtain ⟨bodyEnd, bodyPath, bodyMem, bodyFrame, storePC, values⟩ :=
    execProgram c entry start 6 program validProgram.1 validProgram.2 atSite prePC preFrame
      (initialImage a b d) regs (initialAgrees start a b d truncateReg widthReg largestReg) computed
  have words : arithmeticWords a b d = resultWords (reference c) := arithmeticWords_correct a b d
  have statusKnown : bodyEnd.regs.get? .x10 = some (reference c).status := by
    have got := values .x10 _ status
    change bodyEnd.regs.get? .x10 = some (arithmeticWords a b d).1 at got
    rw [words] at got
    exact got
  have resultKnown : bodyEnd.regs.get? .x16 = some (resultWord c) := by
    have got := values .x16 _ result
    change bodyEnd.regs.get? .x16 = some (arithmeticWords a b d).2 at got
    rw [words] at got
    exact got
  let stagedStore := put bodyEnd .nextPC (c.base + 180#64)
  let patched := patchWord stagedStore c.physical (resultWord c)
  let stored := put patched .PC (c.base + 180#64)
  have storedFrame : frames c stored :=
    framePut c (patchFrame c entry (framePut c bodyFrame .nextPC _ (by simp [modifiedRegister])) _)
      .PC _ (by simp [modifiedRegister])
  have wrote := storeStep c entry bodyFrame storePC (resultWord c) resultKnown
  have returned := returnStep c entry storedFrame (read_put patched .PC (c.base + 180#64))
  let after := put (put (put stored .nextPC (c.base + 180#64 + 2#64)) .nextPC c.target) .PC c.target
  have doneFrame : frames c after :=
    framePut c (framePut c (framePut c storedFrame .nextPC _ (by simp [modifiedRegister]))
      .nextPC c.target (by simp [modifiedRegister])) .PC c.target (by simp [modifiedRegister])
  have storeRetPath : FetchedPath bodyEnd (exitTrace c) after := .step wrote (.step returned (.done _))
  have loadTracePath : FetchedPath c.initial (loadTrace c) start := FetchedPath.ofRun 3 loaded
  have path := loadTracePath.append (bodyPath.append storeRetPath)
  rw [traceParts] at path
  have len : (fixedTrace c).length = sites.length := by simp [fixedTrace]
  have runEq := path.execute
  rw [len] at runEq
  refine ⟨after, runEq, ?_, read_put _ _ _, ?_, doneFrame⟩
  · exact patchCongr stagedStore c.initial (bodyMem.trans preMem) c.physical (resultWord c)
  · have saved : stagedStore.regs.get? .x10 = some (reference c).status :=
      (read_put_other bodyEnd .nextPC .x10 _ (by decide)).trans statusKnown
    have back : stored.regs.get? .x10 = some (reference c).status :=
      (read_put_other patched .PC .x10 _ (by decide)).trans saved
    exact (read_put_other _ .PC .x10 _ (by decide)).trans
      ((read_put_other _ .nextPC .x10 _ (by decide)).trans
        ((read_put_other _ .nextPC .x10 _ (by decide)).trans back))

theorem equal : Expected :=
  ⟨contract, publicTrace_of_contract contract⟩

end Quic.PNDecode.RISCV64Fixed
