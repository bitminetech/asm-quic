import Proofs.QuicOnStreamFrameRISCV64Stage

noncomputable section
namespace Quic.OnStreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def wireLog (p : Buffers) : List Event :=
  [⟨p.entry + 98, 2, []⟩,
   ⟨p.entry + 100, 4, [(.read, p.request, 8)]⟩,
   ⟨p.entry + 104, 4, []⟩,
   ⟨p.entry + 108, 4, []⟩,
   ⟨p.entry + 110, 2, []⟩,
   ⟨p.entry + 112, 4, []⟩]

theorem wire (e : Loaded load a) {m : Bytes} (k : Guarded a s 98)
    (v : View a.b (bytes a s) m)
    (ans : wordAt (bytes a s) (a.b.output+8) = wordAt m (a.b.output+8))
    (st : Staged a.input .linuxRV (bytes a s)) :
    ∃ t, Runs a (wireLog (buffers a)) s t ∧ Limiting a m t := by
  have c := k.base
  have g := e.geometry
  have pos : frameBase (buffers a) + 112 = a.b.limitArgs .linuxRV := by
    rw [limitPos,argPos]
    rfl
  have req := requestCell g 0 (by decide) (by decide)
  rw [BitVec.add_zero] at req
  have fit := req.fit
  have read := (Framed.requestSame e c.frame).connWord a.input g
  have p35 := c.atPC e k.pc
  have rhs35 : HasWord s 24 (pointer a.input) := k.ptr
  obtain ⟨r35,p36⟩ := one_add e p35 (by decide) (lhs := 0) (rhs := 24) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs35 rfl
  rw [show (0 : Address) + (pointer a.input) = pointer a.input from BitVec.zero_add _] at r35 p36
  let u36 := regStep load.actualEntry 98 s 10 (pointer a.input)
  change At (a := a) load u36 100 at p36

  have src : HasWord u36 18 a.b.request := k.inputAddr.regKeep (by decide)
  obtain ⟨r36,p37⟩ := one_load8 e p36 (by decide) (src := 18) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ src 0 rfl a.b.request
    (show a.b.request + 0#64 = a.b.request from BitVec.add_zero _)
    ⟨by decide,req.align,.inl req.hit⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have val : mappedBytes (mapping a u36) a.b.request 8 = BitVec.ofNat 64 (conn a.input) :=
    (mappedWord (a := a) (s := u36) fit (show bytes a s = _ from rfl)).trans read
  rw [val] at r36 p37
  have see : reg u36 .x18 = a.b.request := by
    have h : u36.regs.get? .x18 = some a.b.request := src
    simp [reg,h]
  let u37 := regStep load.actualEntry 100 u36 5 (BitVec.ofNat 64 (conn a.input))
  change At (a := a) load u37 104 at p37
  have lhs37 : HasWord u37 9 (a.b.state) := ((k.state).regKeep (by decide)).regKeep (by decide)
  have rhs37 : HasWord u37 5 (BitVec.ofNat 64 (conn a.input)) := word_set (n := 5) (validReg _ (by decide)) _
  obtain ⟨r37,p38⟩ := one_add e p37 (by decide) (lhs := 9) (rhs := 5) (dst := 11)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs37 rhs37 rfl
  let u38 := regStep load.actualEntry 104 u37 11 (a.b.state + BitVec.ofNat 64 (conn a.input))
  change At (a := a) load u38 108 at p38
  have lhs38 : HasWord u38 2 (frameBase (buffers a)) := (((c.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r38,p39⟩ := one_addi e p38 (by decide) (src := 2) (dst := 12) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs38 112 rfl
  let u39 := regStep load.actualEntry 108 u38 12 (frameBase (buffers a) + 112)
  change At (a := a) load u39 110 at p39
  have rhs39 : HasWord u39 20 (a.b.output) := ((((k.output).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r39,p40⟩ := one_add e p39 (by decide) (lhs := 0) (rhs := 20) (dst := 13)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs39 rfl
  rw [show (0 : Address) + (a.b.output) = a.b.output from BitVec.zero_add _] at r39 p40
  let u40 := regStep load.actualEntry 110 u39 13 (a.b.output)
  change At (a := a) load u40 112 at p40

  obtain ⟨run,atDest,frame,link⟩ := one_call e p40 (by decide) rfl (-224) rfl _
    (limit_target e) (limit_aligned e)
  let t := callStep load.actualEntry 112 a.b.limitsEntry u40
  have sp : HasWord t 2 (frameBase (buffers a)) := ((((((c.sp).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide)
  have receive : HasWord t 12 (frameBase (buffers a)+112) := ((word_set (n := 12) (validReg _ (by decide)) _).regKeep (by decide)).callKeep (by decide)
  rw [pos] at receive
  rw [child_stack a] at sp
  refine ⟨t,?_,c.frame.mem frame rfl,v,c.spill,sp,
    ((((((k.state).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    ((((((k.output).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    ((((((k.inputAddr).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    ((((((k.payload).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    ((((((k.offset).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    ((((((k.stop).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),
    atDest,link,(((((word_set (n := 10) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),(((word_set (n := 11) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),receive,(word_set (n := 13) (validReg _ (by decide)) _).callKeep (by decide),
    ((((((k.slot).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),((((((k.ptr).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).callKeep (by decide),ans,st⟩
  have path := r35.append (r36.append (r37.append (r38.append (r39.append (run)))))
  simp only [observe,e.width,List.cons_append,List.nil_append,see,BitVec.add_zero] at path
  unfold wireLog
  rw [e.entry]
  exact path

def prepareLog (p : Buffers) := stageLog p ++ wireLog p

theorem prepare (e : Loaded load a) (k : Guarded a s 90) :
    ∃ t, Runs a (prepareLog (buffers a)) s t ∧ Limiting a (bytes a s) t := by
  obtain ⟨u,r,k',v,ans,st⟩ := stagePair e k
  obtain ⟨t,run,ready⟩ := wire e k' v ans st
  exact ⟨t,r.append run,ready⟩

end Quic.OnStreamFrame.RISCV64
