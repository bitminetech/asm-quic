import Proofs.QuicTPWriteRISCV64Idle

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

variable {m₀ : Bytes}

def selectLog1 (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 86,fetchWidth (address b.entry 86) 86,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 88,fetchWidth (address b.entry 88) 88,[]⟩]

theorem Cursor.select1 (h : Cursor l a m xs 86 s) (e : Loaded l a)
    (z : Environment a) (fit : xs.length + (TPInt.encode 3 1452).length ≤ 88) :
    ∃ t es, Route engine .linuxRV a.b (children a) ((selectLog1 a.b).map Observation.step ++ es) s t ∧
      IntegerTrace a 1 3 1452 xs.length es ∧
      Cursor l a m (xs ++ TPInt.encode 3 1452) 138 t := by
  have g := e.geometry
  have scope : Scoped .linuxRV a.b (selectLog1 a.b) := by
    unfold selectLog1
    have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
      unfold fetchWidth
      split <;> decide
    have span : (a.b.code .linuxRV).size = 464 := rfl
    refine Scoped.cons (g.observed (by rw [span]; have := (fw 86).2;omega) (fw 86).1 noAccess) ?_
    refine Scoped.cons (g.observed (by rw [span]; have := (fw 88).2;omega) (fw 88).1 noAccess) ?_
    exact Scoped.empty
  have p0 := h.pc
  let u := regStep l.actualEntry 86 s 11 3
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 11) (by decide +kernel)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 rfl 3 rfl
  change At (a := a) l u 88 at p1
  have first : HasWord u 11 3 := word_set (validReg _ (by decide)) _
  have f1 : Steady s u := (Steady.refl _).move (by simp [xreg,ScratchRegister])
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 0) (dst := 12) (by decide +kernel)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 rfl 1452 rfl
  let v2 := regStep l.actualEntry 88 u 12 1452
  change At (a := a) l v2 92 at p2
  have f2 : Steady s v2 := f1.move (by simp [xreg,ScratchRegister])
  have next : Cursor l a m xs (putBegin 1) v2 := by
    refine ⟨p2,h.data,h.carry.next ?_,(h.dst.regKeep (by decide)).regKeep (by decide),f2.sp h.sp⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl <;> exact f2 _ (by simp [ScratchRegister])
  have steps : Runs a (selectLog1 a.b) s v2 := by
    unfold selectLog1
    rw [e.located.entry]
    exact r0.append r1
  have key : HasWord v2 11 3 := first.regKeep (by decide)
  have value : HasWord v2 12 1452 := word_set (validReg _ (by decide)) _
  obtain ⟨t,es,route,trace,c⟩ := next.run (key := 3) (v := 1452) e z key value fit
  exact ⟨t,es,Route.append (.block steps.path scope) route,trace,c⟩

def selectLog2 (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 138,fetchWidth (address b.entry 138) 138,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 140,fetchWidth (address b.entry 140) 140,[(.read,b.config+104,8)]⟩]

theorem Cursor.select2 (h : Cursor l a m xs 138 s) (e : Loaded l a)
    (input : Inputs a.b m₀ x) (initial : Stable .linuxRV a.b m m₀)
    (z : Environment a) (fit : xs.length + (TPInt.encode 4 x.maxData).length ≤ 88) :
    ∃ t es, Route engine .linuxRV a.b (children a) ((selectLog2 a.b).map Observation.step ++ es) s t ∧
      IntegerTrace a 2 4 x.maxData xs.length es ∧
      Cursor l a m (xs ++ TPInt.encode 4 x.maxData) 188 t := by
  have g := e.geometry
  have w := input.maxDataWord g (initial.compose h.data.stable)
  have scope : Scoped .linuxRV a.b (selectLog2 a.b) := by
    unfold selectLog2
    have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
      unfold fetchWidth
      split <;> decide
    have span : (a.b.code .linuxRV).size = 464 := rfl
    refine Scoped.cons (g.observed (by rw [span]; have := (fw 138).2;omega) (fw 138).1 noAccess) ?_
    refine Scoped.cons (g.observed (by rw [span]; have := (fw 140).2;omega) (fw 140).1 (singleAccess w.scope)) ?_
    exact Scoped.empty
  have p0 := h.pc
  let u := regStep l.actualEntry 138 s 11 4
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 11) (by decide +kernel)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 rfl 4 rfl
  change At (a := a) l u 140 at p1
  have first : HasWord u 11 4 := word_set (validReg _ (by decide)) _
  have f1 : Steady s u := (Steady.refl _).move (by simp [xreg,ScratchRegister])
  have cfg : HasWord u 8 a.b.config := h.carry.config.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 8) (dst := 12) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ cfg 104 rfl (a.b.config+104)
    rfl ⟨by decide,w.align,w.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have read := (mappedWord w.fit (show bytes a u = bytes a s from rfl)).trans w.value
  rw [read] at r1 p2
  let v2 := regStep l.actualEntry 140 u 12 (BitVec.ofNat 64 x.maxData.val)
  have addr : reg u .x8 = a.b.config := by
    have q : u.regs.get? .x8 = some a.b.config := cfg
    simp [reg,q]
  change At (a := a) l v2 142 at p2
  have f2 : Steady s v2 := f1.move (by simp [xreg,ScratchRegister])
  have next : Cursor l a m xs (putBegin 2) v2 := by
    refine ⟨p2,h.data,h.carry.next ?_,(h.dst.regKeep (by decide)).regKeep (by decide),f2.sp h.sp⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl <;> exact f2 _ (by simp [ScratchRegister])
  have steps : Runs a (selectLog2 a.b) s v2 := by
    unfold selectLog2
    rw [e.located.entry,← addr]
    exact r0.append r1
  have key : HasWord v2 11 4 := first.regKeep (by decide)
  have value : HasWord v2 12 (BitVec.ofNat 64 x.maxData.val) := word_set (validReg _ (by decide)) _
  obtain ⟨t,es,route,trace,c⟩ := next.run (key := 4) (v := x.maxData) e z key value fit
  exact ⟨t,es,Route.append (.block steps.path scope) route,trace,c⟩

def selectLog3 (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 188,fetchWidth (address b.entry 188) 188,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 190,fetchWidth (address b.entry 190) 190,[(.read,b.config+112,8)]⟩]

theorem Cursor.select3 (h : Cursor l a m xs 188 s) (e : Loaded l a)
    (input : Inputs a.b m₀ x) (initial : Stable .linuxRV a.b m m₀)
    (z : Environment a) (fit : xs.length + (TPInt.encode 5 x.streamData).length ≤ 88) :
    ∃ t es, Route engine .linuxRV a.b (children a) ((selectLog3 a.b).map Observation.step ++ es) s t ∧
      IntegerTrace a 3 5 x.streamData xs.length es ∧
      Cursor l a m (xs ++ TPInt.encode 5 x.streamData) 238 t := by
  have g := e.geometry
  have w := input.streamDataWord g (initial.compose h.data.stable)
  have scope : Scoped .linuxRV a.b (selectLog3 a.b) := by
    unfold selectLog3
    have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
      unfold fetchWidth
      split <;> decide
    have span : (a.b.code .linuxRV).size = 464 := rfl
    refine Scoped.cons (g.observed (by rw [span]; have := (fw 188).2;omega) (fw 188).1 noAccess) ?_
    refine Scoped.cons (g.observed (by rw [span]; have := (fw 190).2;omega) (fw 190).1 (singleAccess w.scope)) ?_
    exact Scoped.empty
  have p0 := h.pc
  let u := regStep l.actualEntry 188 s 11 5
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 11) (by decide +kernel)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 rfl 5 rfl
  change At (a := a) l u 190 at p1
  have first : HasWord u 11 5 := word_set (validReg _ (by decide)) _
  have f1 : Steady s u := (Steady.refl _).move (by simp [xreg,ScratchRegister])
  have cfg : HasWord u 8 a.b.config := h.carry.config.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 8) (dst := 12) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ cfg 112 rfl (a.b.config+112)
    rfl ⟨by decide,w.align,w.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have read := (mappedWord w.fit (show bytes a u = bytes a s from rfl)).trans w.value
  rw [read] at r1 p2
  let v2 := regStep l.actualEntry 190 u 12 (BitVec.ofNat 64 x.streamData.val)
  have addr : reg u .x8 = a.b.config := by
    have q : u.regs.get? .x8 = some a.b.config := cfg
    simp [reg,q]
  change At (a := a) l v2 192 at p2
  have f2 : Steady s v2 := f1.move (by simp [xreg,ScratchRegister])
  have next : Cursor l a m xs (putBegin 3) v2 := by
    refine ⟨p2,h.data,h.carry.next ?_,(h.dst.regKeep (by decide)).regKeep (by decide),f2.sp h.sp⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl <;> exact f2 _ (by simp [ScratchRegister])
  have steps : Runs a (selectLog3 a.b) s v2 := by
    unfold selectLog3
    rw [e.located.entry,← addr]
    exact r0.append r1
  have key : HasWord v2 11 5 := first.regKeep (by decide)
  have value : HasWord v2 12 (BitVec.ofNat 64 x.streamData.val) := word_set (validReg _ (by decide)) _
  obtain ⟨t,es,route,trace,c⟩ := next.run (key := 5) (v := x.streamData) e z key value fit
  exact ⟨t,es,Route.append (.block steps.path scope) route,trace,c⟩

def selectLog4 (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 238,fetchWidth (address b.entry 238) 238,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 240,fetchWidth (address b.entry 240) 240,[(.read,b.config+112,8)]⟩]

theorem Cursor.select4 (h : Cursor l a m xs 238 s) (e : Loaded l a)
    (input : Inputs a.b m₀ x) (initial : Stable .linuxRV a.b m m₀)
    (z : Environment a) (fit : xs.length + (TPInt.encode 6 x.streamData).length ≤ 88) :
    ∃ t es, Route engine .linuxRV a.b (children a) ((selectLog4 a.b).map Observation.step ++ es) s t ∧
      IntegerTrace a 4 6 x.streamData xs.length es ∧
      Cursor l a m (xs ++ TPInt.encode 6 x.streamData) 288 t := by
  have g := e.geometry
  have w := input.streamDataWord g (initial.compose h.data.stable)
  have scope : Scoped .linuxRV a.b (selectLog4 a.b) := by
    unfold selectLog4
    have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
      unfold fetchWidth
      split <;> decide
    have span : (a.b.code .linuxRV).size = 464 := rfl
    refine Scoped.cons (g.observed (by rw [span]; have := (fw 238).2;omega) (fw 238).1 noAccess) ?_
    refine Scoped.cons (g.observed (by rw [span]; have := (fw 240).2;omega) (fw 240).1 (singleAccess w.scope)) ?_
    exact Scoped.empty
  have p0 := h.pc
  let u := regStep l.actualEntry 238 s 11 6
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 11) (by decide +kernel)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 rfl 6 rfl
  change At (a := a) l u 240 at p1
  have first : HasWord u 11 6 := word_set (validReg _ (by decide)) _
  have f1 : Steady s u := (Steady.refl _).move (by simp [xreg,ScratchRegister])
  have cfg : HasWord u 8 a.b.config := h.carry.config.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 8) (dst := 12) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ cfg 112 rfl (a.b.config+112)
    rfl ⟨by decide,w.align,w.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have read := (mappedWord w.fit (show bytes a u = bytes a s from rfl)).trans w.value
  rw [read] at r1 p2
  let v2 := regStep l.actualEntry 240 u 12 (BitVec.ofNat 64 x.streamData.val)
  have addr : reg u .x8 = a.b.config := by
    have q : u.regs.get? .x8 = some a.b.config := cfg
    simp [reg,q]
  change At (a := a) l v2 242 at p2
  have f2 : Steady s v2 := f1.move (by simp [xreg,ScratchRegister])
  have next : Cursor l a m xs (putBegin 4) v2 := by
    refine ⟨p2,h.data,h.carry.next ?_,(h.dst.regKeep (by decide)).regKeep (by decide),f2.sp h.sp⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl <;> exact f2 _ (by simp [ScratchRegister])
  have steps : Runs a (selectLog4 a.b) s v2 := by
    unfold selectLog4
    rw [e.located.entry,← addr]
    exact r0.append r1
  have key : HasWord v2 11 6 := first.regKeep (by decide)
  have value : HasWord v2 12 (BitVec.ofNat 64 x.streamData.val) := word_set (validReg _ (by decide)) _
  obtain ⟨t,es,route,trace,c⟩ := next.run (key := 6) (v := x.streamData) e z key value fit
  exact ⟨t,es,Route.append (.block steps.path scope) route,trace,c⟩

def selectLog5 (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 288,fetchWidth (address b.entry 288) 288,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 290,fetchWidth (address b.entry 290) 290,[(.read,b.config+120,8)]⟩]

theorem Cursor.select5 (h : Cursor l a m xs 288 s) (e : Loaded l a)
    (input : Inputs a.b m₀ x) (initial : Stable .linuxRV a.b m m₀)
    (z : Environment a) (fit : xs.length + (TPInt.encode 8 x.maxStreams).length ≤ 88) :
    ∃ t es, Route engine .linuxRV a.b (children a) ((selectLog5 a.b).map Observation.step ++ es) s t ∧
      IntegerTrace a 5 8 x.maxStreams xs.length es ∧
      Cursor l a m (xs ++ TPInt.encode 8 x.maxStreams) 338 t := by
  have g := e.geometry
  have w := input.maxStreamsWord g (initial.compose h.data.stable)
  have scope : Scoped .linuxRV a.b (selectLog5 a.b) := by
    unfold selectLog5
    have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
      unfold fetchWidth
      split <;> decide
    have span : (a.b.code .linuxRV).size = 464 := rfl
    refine Scoped.cons (g.observed (by rw [span]; have := (fw 288).2;omega) (fw 288).1 noAccess) ?_
    refine Scoped.cons (g.observed (by rw [span]; have := (fw 290).2;omega) (fw 290).1 (singleAccess w.scope)) ?_
    exact Scoped.empty
  have p0 := h.pc
  let u := regStep l.actualEntry 288 s 11 8
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 0) (dst := 11) (by decide +kernel)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 rfl 8 rfl
  change At (a := a) l u 290 at p1
  have first : HasWord u 11 8 := word_set (validReg _ (by decide)) _
  have f1 : Steady s u := (Steady.refl _).move (by simp [xreg,ScratchRegister])
  have cfg : HasWord u 8 a.b.config := h.carry.config.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_load8 e p1 (src := 8) (dst := 12) (by decide +kernel)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ cfg 120 rfl (a.b.config+120)
    rfl ⟨by decide,w.align,w.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have read := (mappedWord w.fit (show bytes a u = bytes a s from rfl)).trans w.value
  rw [read] at r1 p2
  let v2 := regStep l.actualEntry 290 u 12 (BitVec.ofNat 64 x.maxStreams.val)
  have addr : reg u .x8 = a.b.config := by
    have q : u.regs.get? .x8 = some a.b.config := cfg
    simp [reg,q]
  change At (a := a) l v2 292 at p2
  have f2 : Steady s v2 := f1.move (by simp [xreg,ScratchRegister])
  have next : Cursor l a m xs (putBegin 5) v2 := by
    refine ⟨p2,h.data,h.carry.next ?_,(h.dst.regKeep (by decide)).regKeep (by decide),f2.sp h.sp⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl <;> exact f2 _ (by simp [ScratchRegister])
  have steps : Runs a (selectLog5 a.b) s v2 := by
    unfold selectLog5
    rw [e.located.entry,← addr]
    exact r0.append r1
  have key : HasWord v2 11 8 := first.regKeep (by decide)
  have value : HasWord v2 12 (BitVec.ofNat 64 x.maxStreams.val) := word_set (validReg _ (by decide)) _
  obtain ⟨t,es,route,trace,c⟩ := next.run (key := 8) (v := x.maxStreams) e z key value fit
  exact ⟨t,es,Route.append (.block steps.path scope) route,trace,c⟩

end Quic.TPWrite.RISCV64
