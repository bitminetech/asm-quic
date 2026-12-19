import Proofs.QuicFrameStreamRequest
import Proofs.QuicFrameStreamRISCV64Push

noncomputable section
namespace Quic.FrameStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure Epilogue (a : Invocation) (m : Bytes) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes a s) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes a s)
  sp : HasWord s 2 (frameBase (buffers a))

variable {m : Bytes}

theorem Epilogue.atPC (c : Epilogue a m s) (e : Loaded load a) {off : Nat}
    (pc : s.regs.get? .PC = some (address (buffers a).entry off)) : At (a := a) load s off :=
  ⟨by rwa [← e.entry], c.frame.1⟩

def Initialized (s : RAMMachine) := ∀ j ∈ [.x2,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15,.x16,.x17,
    .x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29,.x30,.x31], (s.regs.get? j).isSome = true

theorem Initialized.write {base v : Address} {off dst : Nat} (h : Initialized s) :
    Initialized (regStep base off s dst v) := by
  intro j hj
  have pc : j ≠ .PC := by rintro rfl; contradiction
  have np : j ≠ .nextPC := by rintro rfl; contradiction
  unfold regStep stage
  rw [read_put_other _ _ _ _ pc]
  by_cases w : j = xreg dst
  · subst j
    simp only [read_put,Option.isSome_some]
  rw [read_put_other _ _ _ _ w, read_put_other _ _ _ _ np]
  exact h j hj

structure Unpacked (a : Invocation) (s : RAMMachine) : Prop where
  base : Epilogue a (original a) s
  state : HasWord s 9 (a.b.state)
  packet : HasWord s 18 (a.b.packet)
  output : HasWord s 19 (a.b.output)
  kind : HasWord s 20 (BitVec.ofNat 64 a.input.q.kind)
  stop : HasWord s 11 (BitVec.ofNat 64 a.input.q.stop)
  conn : HasWord s 7 (BitVec.ofNat 64 a.input.q.conn)
  first : HasWord s 5 (BitVec.ofNat 64 a.input.q.first)
  init : Initialized s

def unpackLog (p : Buffers) : List Event :=
  [⟨p.entry + 22, 2, []⟩,
   ⟨p.entry + 24, 4, []⟩,
   ⟨p.entry + 26, 2, []⟩,
   ⟨p.entry + 28, 4, [(.read, p.request, 8)]⟩,
   ⟨p.entry + 32, 4, [(.read, p.request + 8, 8)]⟩,
   ⟨p.entry + 36, 4, [(.read, p.request + 24, 8)]⟩,
   ⟨p.entry + 40, 4, [(.read, p.request + 16, 8)]⟩]

theorem unpack (e : Loaded load a) (c : Pushed a s 10 22) :
    ∃ t, Runs a (unpackLog (buffers a)) s t ∧ Unpacked a t ∧ At (a := a) load t 42 := by
  obtain ⟨view,spill⟩ := c.saving.done
  have w0 := requestCell e.geometry 0 (by decide) (by decide)
  have w8 := requestCell e.geometry 8 (by decide) (by decide)
  have w16 := requestCell e.geometry 16 (by decide) (by decide)
  have w24 := requestCell e.geometry 24 (by decide) (by decide)
  have p11 : At (a := a) load s 22 := ⟨by rw [← e.entry]; exact c.pc,c.frame.1⟩
  have init : Initialized s := by
    intro j hj
    by_cases sp : j = .x2
    · subst j; rw [show s.regs.get? .x2 = some _ from c.sp]; rfl
    rw [c.kept j (by rintro rfl; contradiction) (by rintro rfl; contradiction) sp]
    exact e.registers j hj
  have state : HasWord s 10 a.b.state :=
    (c.kept .x10 (by decide) (by decide) (by decide)).trans e.state
  have request : HasWord s 11 a.b.request :=
    (c.kept .x11 (by decide) (by decide) (by decide)).trans e.request
  have data : HasWord s 12 a.b.packet :=
    (c.kept .x12 (by decide) (by decide) (by decide)).trans e.packet
  have output : HasWord s 13 a.b.output :=
    (c.kept .x13 (by decide) (by decide) (by decide)).trans e.output
  have rhs11 : HasWord s 10 (a.b.state) := state
  obtain ⟨r11,p12⟩ := one_add e p11 (by decide) (lhs := 0) (rhs := 10) (dst := 9)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs11 rfl
  rw [show (0 : Address) + (a.b.state) = a.b.state from BitVec.zero_add _] at r11 p12
  let u12 := regStep load.actualEntry 22 s 9 (a.b.state)
  change At (a := a) load u12 24 at p12
  have rhs12 : HasWord u12 12 (a.b.packet) := (data).regKeep (by decide)
  obtain ⟨r12,p13⟩ := one_add e p12 (by decide) (lhs := 0) (rhs := 12) (dst := 18)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs12 rfl
  rw [show (0 : Address) + (a.b.packet) = a.b.packet from BitVec.zero_add _] at r12 p13
  let u13 := regStep load.actualEntry 24 u12 18 (a.b.packet)
  change At (a := a) load u13 26 at p13
  have rhs13 : HasWord u13 13 (a.b.output) := ((output).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r13,p14⟩ := one_add e p13 (by decide) (lhs := 0) (rhs := 13) (dst := 19)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs13 rfl
  rw [show (0 : Address) + (a.b.output) = a.b.output from BitVec.zero_add _] at r13 p14
  let u14 := regStep load.actualEntry 26 u13 19 (a.b.output)
  change At (a := a) load u14 28 at p14
  have read14 := view.connWord a.input e.geometry
  have x14 : HasWord u14 11 (a.b.request) := (((request).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have val14 : mappedBytes (mapping a u14) (a.b.request+0) 8 = (BitVec.ofNat 64 a.input.q.conn) :=
    (mappedWord (m := bytes a s) w0.fit rfl).trans read14
  obtain ⟨r14,p15⟩ := one_load8 e p14 (by decide) (src := 11) (dst := 7)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x14 0 rfl
    (a.b.request+0) rfl ⟨by decide,w0.align,(.inl w0.hit)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val14] at r14 p15
  have see14 : reg u14 .x11 = a.b.request := by
    have val : u14.regs.get? .x11 = some (a.b.request) := x14
    simp [reg,val]
  let u15 := regStep load.actualEntry 28 u14 7 (BitVec.ofNat 64 a.input.q.conn)
  change At (a := a) load u15 32 at p15
  have read15 := view.firstWord a.input e.geometry
  have x15 : HasWord u15 11 (a.b.request) := ((((request).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have val15 : mappedBytes (mapping a u15) (a.b.request+8) 8 = (BitVec.ofNat 64 a.input.q.first) :=
    (mappedWord (m := bytes a s) w8.fit rfl).trans read15
  obtain ⟨r15,p16⟩ := one_load8 e p15 (by decide) (src := 11) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x15 8 rfl
    (a.b.request+8) rfl ⟨by decide,w8.align,(.inl w8.hit)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val15] at r15 p16
  have see15 : reg u15 .x11 = a.b.request := by
    have val : u15.regs.get? .x11 = some (a.b.request) := x15
    simp [reg,val]
  let u16 := regStep load.actualEntry 32 u15 5 (BitVec.ofNat 64 a.input.q.first)
  change At (a := a) load u16 36 at p16
  have read16 := view.kindWord a.input e.geometry
  have x16 : HasWord u16 11 (a.b.request) := (((((request).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have val16 : mappedBytes (mapping a u16) (a.b.request+24) 8 = (BitVec.ofNat 64 a.input.q.kind) :=
    (mappedWord (m := bytes a s) w24.fit rfl).trans read16
  obtain ⟨r16,p17⟩ := one_load8 e p16 (by decide) (src := 11) (dst := 20)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x16 24 rfl
    (a.b.request+24) rfl ⟨by decide,w24.align,(.inl w24.hit)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val16] at r16 p17
  have see16 : reg u16 .x11 = a.b.request := by
    have val : u16.regs.get? .x11 = some (a.b.request) := x16
    simp [reg,val]
  let u17 := regStep load.actualEntry 36 u16 20 (BitVec.ofNat 64 a.input.q.kind)
  change At (a := a) load u17 40 at p17
  have read17 := view.stopWord a.input e.geometry
  have x17 : HasWord u17 11 (a.b.request) := ((((((request).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have val17 : mappedBytes (mapping a u17) (a.b.request+16) 8 = (BitVec.ofNat 64 a.input.q.stop) :=
    (mappedWord (m := bytes a s) w16.fit rfl).trans read17
  obtain ⟨r17,p18⟩ := one_load8 e p17 (by decide) (src := 11) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x17 16 rfl
    (a.b.request+16) rfl ⟨by decide,w16.align,(.inl w16.hit)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val17] at r17 p18
  have see17 : reg u17 .x11 = a.b.request := by
    have val : u17.regs.get? .x11 = some (a.b.request) := x17
    simp [reg,val]
  let u18 := regStep load.actualEntry 40 u17 11 (BitVec.ofNat 64 a.input.q.stop)
  change At (a := a) load u18 42 at p18
  have run := r11.append (r12.append (r13.append (r14.append (r15.append (r16.append (r17))))))
  simp only [observe,see14,see15,see16,see17,e.width,e.entry,List.nil_append,List.cons_append] at run
  refine ⟨u18,?_,⟨⟨c.frame.mem p18.frame rfl,view,spill,
    (((((((c.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)⟩,
    ((((((word_set (n := 9) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    (((((word_set (n := 18) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    ((((word_set (n := 19) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    (word_set (n := 20) (validReg _ (by decide)) _).regKeep (by decide),
    word_set (n := 11) (validReg _ (by decide)) _,
    (((word_set (n := 7) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide),
    ((word_set (n := 5) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide),
    init.write.write.write.write.write.write.write⟩,p18⟩
  simpa only [unpackLog,e.entry,BitVec.add_zero] using run

end Quic.FrameStream.RISCV64
