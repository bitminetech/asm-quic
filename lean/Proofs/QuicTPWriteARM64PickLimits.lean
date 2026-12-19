import Proofs.QuicTPWriteARM64Idle

namespace Quic.TPWrite.ARM64

open Arm64
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

variable {m₀ : Bytes}

def selectLog1 (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 124,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 128,4,[]⟩]

theorem Cursor.select1 (h : Cursor a m xs 124 s) (e : Loaded l a)
    (z : Environment a) (fit : xs.length + (TPInt.encode 3 1452).length ≤ 88) :
    ∃ t es, Route engine os.profile a.b (children a) ((selectLog1 a.b).map Observation.step ++ es) s t ∧
      IntegerTrace a 1 3 1452 xs.length es ∧
      Cursor a m (xs ++ TPInt.encode 3 1452) 200 t := by
  have g := e.geometry
  have scope : Scoped os.profile a.b (selectLog1 a.b) := by
    unfold selectLog1
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    exact Scoped.empty
  have p0 := h.pc
  let u1 := opd2800061 s
  have r0 := site31 e p0
  have p1 : At a u1 128 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  let u2 := opd280b582 u1
  have r1 := site32 e p1
  have p2 : At a u2 132 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u1.pc + BitVec.ofNat 64 4 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  have run := r0.append (r1)
  have steps : Runs a (selectLog1 a.b) s u2 := by
    unfold selectLog1
    exact run
  have next : Cursor a m xs (putBegin 1) u2 := by
    refine ⟨p2,h.data,h.carry.next rfl ?_,h.dst,h.sp⟩
    intro j hj lt
    change ((s.regs.write 1 _).write 2 _).read j = s.regs.read j
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 2 by bv_omega),
      if_neg (show j ≠ 1 by bv_omega)]
  obtain ⟨t,es,route,trace,c⟩ := next.run (key := 3) (v := 1452) e z rfl rfl fit
  exact ⟨t,es,Route.append (.block steps scope) route,trace,c⟩

def selectLog2 (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 200,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 204,4,[(.read,b.config+104,8)]⟩]

theorem Cursor.select2 (h : Cursor a m xs 200 s) (e : Loaded l a)
    (input : Inputs a.b m₀ x) (initial : Stable os.profile a.b m m₀)
    (z : Environment a) (fit : xs.length + (TPInt.encode 4 x.maxData).length ≤ 88) :
    ∃ t es, Route engine os.profile a.b (children a) ((selectLog2 a.b).map Observation.step ++ es) s t ∧
      IntegerTrace a 2 4 x.maxData xs.length es ∧
      Cursor a m (xs ++ TPInt.encode 4 x.maxData) 276 t := by
  have g := e.geometry
  have w := input.maxDataWord g (initial.compose h.data.stable)
  have scope : Scoped os.profile a.b (selectLog2 a.b) := by
    unfold selectLog2
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess w.scope)) ?_
    exact Scoped.empty
  have p0 := h.pc
  let u1 := opd2800081 s
  have r0 := site50 e p0
  have p1 : At a u1 204 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  let u2 := opf9403682 u1
  have r1 := site51 e p1 (p1.frame.read e _ _ (by
    change reads os.profile a.b (reg s 20+104) 8
    rw [h.carry.config]
    exact w.scope))
  have p2 : At a u2 208 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u1.pc + BitVec.ofNat 64 4 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  have run := r0.append (r1)
  have steps : Runs a (selectLog2 a.b) s u2 := by
    unfold selectLog2
    rw [← h.carry.config]
    exact run
  have next : Cursor a m xs (putBegin 2) u2 := by
    refine ⟨p2,h.data,h.carry.next rfl ?_,h.dst,h.sp⟩
    intro j hj lt
    change ((s.regs.write 1 _).write 2 _).read j = s.regs.read j
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 2 by bv_omega),
      if_neg (show j ≠ 1 by bv_omega)]
  have value : reg u2 2 = BitVec.ofNat 64 x.maxData.val := by
    change s.mem.read64 (reg s 20+104) = _
    rw [h.carry.config,read_word _ _ w.fit,w.value]
  obtain ⟨t,es,route,trace,c⟩ := next.run (key := 4) (v := x.maxData) e z rfl value fit
  exact ⟨t,es,Route.append (.block steps scope) route,trace,c⟩

def selectLog3 (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 276,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 280,4,[(.read,b.config+112,8)]⟩]

theorem Cursor.select3 (h : Cursor a m xs 276 s) (e : Loaded l a)
    (input : Inputs a.b m₀ x) (initial : Stable os.profile a.b m m₀)
    (z : Environment a) (fit : xs.length + (TPInt.encode 5 x.streamData).length ≤ 88) :
    ∃ t es, Route engine os.profile a.b (children a) ((selectLog3 a.b).map Observation.step ++ es) s t ∧
      IntegerTrace a 3 5 x.streamData xs.length es ∧
      Cursor a m (xs ++ TPInt.encode 5 x.streamData) 352 t := by
  have g := e.geometry
  have w := input.streamDataWord g (initial.compose h.data.stable)
  have scope : Scoped os.profile a.b (selectLog3 a.b) := by
    unfold selectLog3
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess w.scope)) ?_
    exact Scoped.empty
  have p0 := h.pc
  let u1 := opd28000a1 s
  have r0 := site69 e p0
  have p1 : At a u1 280 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  let u2 := opf9403a82 u1
  have r1 := site70 e p1 (p1.frame.read e _ _ (by
    change reads os.profile a.b (reg s 20+112) 8
    rw [h.carry.config]
    exact w.scope))
  have p2 : At a u2 284 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u1.pc + BitVec.ofNat 64 4 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  have run := r0.append (r1)
  have steps : Runs a (selectLog3 a.b) s u2 := by
    unfold selectLog3
    rw [← h.carry.config]
    exact run
  have next : Cursor a m xs (putBegin 3) u2 := by
    refine ⟨p2,h.data,h.carry.next rfl ?_,h.dst,h.sp⟩
    intro j hj lt
    change ((s.regs.write 1 _).write 2 _).read j = s.regs.read j
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 2 by bv_omega),
      if_neg (show j ≠ 1 by bv_omega)]
  have value : reg u2 2 = BitVec.ofNat 64 x.streamData.val := by
    change s.mem.read64 (reg s 20+112) = _
    rw [h.carry.config,read_word _ _ w.fit,w.value]
  obtain ⟨t,es,route,trace,c⟩ := next.run (key := 5) (v := x.streamData) e z rfl value fit
  exact ⟨t,es,Route.append (.block steps scope) route,trace,c⟩

def selectLog4 (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 352,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 356,4,[(.read,b.config+112,8)]⟩]

theorem Cursor.select4 (h : Cursor a m xs 352 s) (e : Loaded l a)
    (input : Inputs a.b m₀ x) (initial : Stable os.profile a.b m m₀)
    (z : Environment a) (fit : xs.length + (TPInt.encode 6 x.streamData).length ≤ 88) :
    ∃ t es, Route engine os.profile a.b (children a) ((selectLog4 a.b).map Observation.step ++ es) s t ∧
      IntegerTrace a 4 6 x.streamData xs.length es ∧
      Cursor a m (xs ++ TPInt.encode 6 x.streamData) 428 t := by
  have g := e.geometry
  have w := input.streamDataWord g (initial.compose h.data.stable)
  have scope : Scoped os.profile a.b (selectLog4 a.b) := by
    unfold selectLog4
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess w.scope)) ?_
    exact Scoped.empty
  have p0 := h.pc
  let u1 := opd28000c1 s
  have r0 := site88 e p0
  have p1 : At a u1 356 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  let u2 := opf9403a82 u1
  have r1 := site89 e p1 (p1.frame.read e _ _ (by
    change reads os.profile a.b (reg s 20+112) 8
    rw [h.carry.config]
    exact w.scope))
  have p2 : At a u2 360 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u1.pc + BitVec.ofNat 64 4 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  have run := r0.append (r1)
  have steps : Runs a (selectLog4 a.b) s u2 := by
    unfold selectLog4
    rw [← h.carry.config]
    exact run
  have next : Cursor a m xs (putBegin 4) u2 := by
    refine ⟨p2,h.data,h.carry.next rfl ?_,h.dst,h.sp⟩
    intro j hj lt
    change ((s.regs.write 1 _).write 2 _).read j = s.regs.read j
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 2 by bv_omega),
      if_neg (show j ≠ 1 by bv_omega)]
  have value : reg u2 2 = BitVec.ofNat 64 x.streamData.val := by
    change s.mem.read64 (reg s 20+112) = _
    rw [h.carry.config,read_word _ _ w.fit,w.value]
  obtain ⟨t,es,route,trace,c⟩ := next.run (key := 6) (v := x.streamData) e z rfl value fit
  exact ⟨t,es,Route.append (.block steps scope) route,trace,c⟩

def selectLog5 (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 428,4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 432,4,[(.read,b.config+120,8)]⟩]

theorem Cursor.select5 (h : Cursor a m xs 428 s) (e : Loaded l a)
    (input : Inputs a.b m₀ x) (initial : Stable os.profile a.b m m₀)
    (z : Environment a) (fit : xs.length + (TPInt.encode 8 x.maxStreams).length ≤ 88) :
    ∃ t es, Route engine os.profile a.b (children a) ((selectLog5 a.b).map Observation.step ++ es) s t ∧
      IntegerTrace a 5 8 x.maxStreams xs.length es ∧
      Cursor a m (xs ++ TPInt.encode 8 x.maxStreams) 504 t := by
  have g := e.geometry
  have w := input.maxStreamsWord g (initial.compose h.data.stable)
  have scope : Scoped os.profile a.b (selectLog5 a.b) := by
    unfold selectLog5
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) noAccess) ?_
    refine Scoped.cons (g.observed (by rw [size os];decide) (by decide) (singleAccess w.scope)) ?_
    exact Scoped.empty
  have p0 := h.pc
  let u1 := opd2800101 s
  have r0 := site107 e p0
  have p1 : At a u1 432 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change s.pc + BitVec.ofNat 64 4 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  let u2 := opf9403e82 u1
  have r1 := site108 e p1 (p1.frame.read e _ _ (by
    change reads os.profile a.b (reg s 20+120) 8
    rw [h.carry.config]
    exact w.scope))
  have p2 : At a u2 436 := by
    refine ⟨?_,p0.live,p0.frame⟩
    change u1.pc + BitVec.ofNat 64 4 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  have run := r0.append (r1)
  have steps : Runs a (selectLog5 a.b) s u2 := by
    unfold selectLog5
    rw [← h.carry.config]
    exact run
  have next : Cursor a m xs (putBegin 5) u2 := by
    refine ⟨p2,h.data,h.carry.next rfl ?_,h.dst,h.sp⟩
    intro j hj lt
    change ((s.regs.write 1 _).write 2 _).read j = s.regs.read j
    simp only [RegFile.read,RegFile.write,if_neg (show j ≠ 2 by bv_omega),
      if_neg (show j ≠ 1 by bv_omega)]
  have value : reg u2 2 = BitVec.ofNat 64 x.maxStreams.val := by
    change s.mem.read64 (reg s 20+120) = _
    rw [h.carry.config,read_word _ _ w.fit,w.value]
  obtain ⟨t,es,route,trace,c⟩ := next.run (key := 8) (v := x.maxStreams) e z rfl value fit
  exact ⟨t,es,Route.append (.block steps scope) route,trace,c⟩

end Quic.TPWrite.ARM64
