import Proofs.QuicLayoutARM64Validate
import Proofs.QuicLayoutARM64Publish
import Proofs.QuicLayoutARM64Trace

namespace Quic.Layout.ARM64

open Arm64 Registered
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load LoadPreserved Access Event Fits)

set_option maxRecDepth 8192
set_option maxHeartbeats 200000

private def ValidationReads (s : State) : Prop :=
  ∀ off : Nat, off ≤ 184 → s.mem.canRead (configPtr s + BitVec.ofNat 64 off) 8 = true

private def wordView (s : State) (off : Nat) := (s.mem.read64 (configPtr s + BitVec.ofNat 64 off)).toNat

private def heapOK (word : Address) : Prop :=
  2^16 ≤ word.toNat ∧ word.toNat ≤ 2^40 ∧ word.toNat &&& (word.toNat - 1) = 0

private instance (w : Address) : Decidable (heapOK w) := by
  unfold heapOK
  infer_instance

private structure ValidationPath (base : Address) (start : State) (next steps : Nat)
    (accept : Prop) [Decidable accept] where
  trace : List Observation
  result : State
  path : BeforeReturn (program base) start trace result
  mem : result.mem = start.mem
  running : result.status = start.status
  configAddress : configPtr result = configPtr start
  outputAddress : outputPtr result = outputPtr start
  pc : result.pc = base + (if accept then BitVec.ofNat 64 next else 384)
  length : trace.length ≤ steps

private theorem ValidationPath.transferReads {base : Address} {s : State} {next steps : Nat}
    {ok : Prop} [Decidable ok] (p : ValidationPath base s next steps ok) (read : ValidationReads s) :
    ValidationReads p.result := by
  intro off h
  rw [p.mem, p.configAddress]
  exact read off h

private theorem ValidationPath.config {base : Address} {s : State} {next steps : Nat}
    {ok : Prop} [Decidable ok] (p : ValidationPath base s next steps ok) :
    config (byteAt p.result (configPtr p.result)) = config (byteAt s (configPtr s)) := by
  change Quic.Layout.config (byteAt p.result (configPtr p.result)) = _
  rw [p.configAddress]
  congr 1
  funext i
  simp only [byteAt, p.mem]

private theorem ValidationPath.position {base : Address} {s : State} {next steps : Nat} {ok : Prop}
    [Decidable ok] (p : ValidationPath base s next steps ok) (h : ok) :
    p.result.pc = base + BitVec.ofNat 64 next := by rw [p.pc, if_pos h]

private abbrev ValidationPath.recheck {base : Address} {s : State} {next steps : Nat}
    {ok alternative : Prop} [Decidable ok] [Decidable alternative]
    (p : ValidationPath base s next steps ok) (same : ok ↔ alternative) :
    ValidationPath base s next steps alternative where
  trace := p.trace
  result := p.result
  path := p.path
  mem := p.mem
  running := p.running
  configAddress := p.configAddress
  outputAddress := p.outputAddress
  pc := by
    rw [p.pc]
    by_cases h : ok
    · rw [if_pos h, if_pos (same.mp h)]
    · rw [if_neg h, if_neg (fun k => h (same.mpr k))]
  length := p.length

private abbrev ValidationPath.stopped {base : Address} {s : State} {next steps : Nat}
    {ok : Prop} [Decidable ok] (p : ValidationPath base s next steps ok) (bad : ¬ok)
    (target remaining : Nat) (new : Prop) [Decidable new] (stillBad : ¬new) :
    ValidationPath base s target (steps + remaining) new where
  trace := p.trace
  result := p.result
  path := p.path
  mem := p.mem
  running := p.running
  configAddress := p.configAddress
  outputAddress := p.outputAddress
  pc := by rw [p.pc, if_neg bad, if_neg stillBad]
  length := Nat.le_trans p.length (Nat.le_add_right _ _)

private abbrev ValidationPath.progress {base : Address} {s : State}
    {next target steps remaining : Nat} {ok after : Prop} [Decidable ok] [Decidable after]
    (p : ValidationPath base s next steps ok) (pass : ok)
    (q : ValidationPath base p.result target remaining after) :
    ValidationPath base s target (steps + remaining) (ok ∧ after) where
  trace := p.trace ++ q.trace
  result := q.result
  path := p.path.join q.path
  mem := q.mem.trans p.mem
  running := q.running.trans p.running
  configAddress := q.configAddress.trans p.configAddress
  outputAddress := q.outputAddress.trans p.outputAddress
  pc := by
    rw [q.pc]
    by_cases h : after
    · rw [if_pos h, if_pos ⟨pass, h⟩]
    · rw [if_neg h, if_neg (fun k => h k.2)]
  length := by rw [List.length_append]; exact Nat.add_le_add p.length q.length

private def ConfigView (s : State) : Config := config (byteAt s (configPtr s))

private theorem ValidationPath.sameConfig {base : Address} {s : State} {next steps : Nat}
    {ok : Prop} [Decidable ok] (p : ValidationPath base s next steps ok) :
    ConfigView p.result = ConfigView s := p.config

private def countBounds (c : Config) : Prop := 0 < c.connections ∧ c.connections < 2^16
private def streamBounds (c : Config) : Prop := 0 < c.streams ∧ c.streams ≤ 2^20
private def heapBounds (c : Config) : Prop :=
  2^16 ≤ c.heapBytes ∧ c.heapBytes ≤ 2^40 ∧ c.heapBytes &&& (c.heapBytes - 1) = 0

private instance (c : Config) : Decidable (countBounds c) := by unfold countBounds; infer_instance
private instance (c : Config) : Decidable (streamBounds c) := by unfold streamBounds; infer_instance
private instance (c : Config) : Decidable (heapBounds c) := by unfold heapBounds; infer_instance

private theorem config_connections (bytes : Bytes) : (config bytes).connections = readWord bytes 56 := by simp only [config]
private theorem config_streams (bytes : Bytes) : (config bytes).streams = readWord bytes 64 := by simp only [config]
private theorem config_heap (bytes : Bytes) : (config bytes).heapBytes = readWord bytes 72 := by simp only [config]

private theorem countView (s : State) : (ConfigView s).connections = wordView s 56 := by
  unfold ConfigView
  rw [config_connections]
  exact readWord_at s (configPtr s) 56

private theorem streamView (s : State) : (ConfigView s).streams = wordView s 64 := by
  unfold ConfigView
  rw [config_streams]
  exact readWord_at s (configPtr s) 64

private theorem heapView (s : State) : (ConfigView s).heapBytes = wordView s 72 := by
  unfold ConfigView
  rw [config_heap]
  exact readWord_at s (configPtr s) 72

private theorem checkConnections {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 68)
    (read : ValidationReads s) :
    ∃ p : ValidationPath base s 88 5 (countBounds (ConfigView s)),
      (p.result.readReg64 (.gpr 9)).toNat = (ConfigView s).connections := by
  obtain ⟨tr,t,path,mem,live,cfg,out,conn,pos,len⟩ := connectionCountCheck code running pc (read 56 (by decide))
  have cond : (0 < wordView s 56 ∧ wordView s 56 < 2^16) ↔ countBounds (ConfigView s) := by
    unfold countBounds
    rw [countView]
  let p : ValidationPath base s 88 5 (0 < wordView s 56 ∧ wordView s 56 < 2^16) :=
    ⟨tr,t,path,mem,live.trans running.symm,cfg,out,pos,len⟩
  exact ⟨p.recheck cond, (congrArg BitVec.toNat conn).trans (countView s).symm⟩

private theorem checkStreams {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 88)
    (read : ValidationReads s) :
    ∃ p : ValidationPath base s 108 5 (streamBounds (ConfigView s)),
      (p.result.readReg64 (.gpr 10)).toNat = (ConfigView s).streams ∧
      p.result.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) := by
  obtain ⟨tr,t,path,mem,live,cfg,out,value,pos,len,keep⟩ := streamCountCheck code running pc (read 64 (by decide))
  have cond : (0 < wordView s 64 ∧ wordView s 64 ≤ 2^20) ↔ streamBounds (ConfigView s) := by
    unfold streamBounds
    rw [streamView]
  let p : ValidationPath base s 108 5 (0 < wordView s 64 ∧ wordView s 64 ≤ 2^20) :=
    ⟨tr,t,path,mem,live.trans running.symm,cfg,out,pos,len⟩
  exact ⟨p.recheck cond, (congrArg BitVec.toNat value).trans (streamView s).symm, keep⟩

private theorem checkHeap {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 108)
    (read : ValidationReads s) :
    ∃ p : ValidationPath base s 152 11 (heapBounds (ConfigView s)),
      (p.result.readReg64 (.gpr 11)).toNat = (ConfigView s).heapBytes ∧
      p.result.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) ∧
      p.result.readReg64 (.gpr 10) = s.readReg64 (.gpr 10) := by
  obtain ⟨tr,t,path,mem,live,cfg,out,conn,stream,value,pos,len⟩ := heapCheck code running pc (read 72 (by decide))
  have cond : heapOK (s.mem.read64 (configPtr s + 72)) ↔ heapBounds (ConfigView s) := by
    unfold heapBounds
    rw [heapView]
    rfl
  let p : ValidationPath base s 152 11 (heapOK (s.mem.read64 (configPtr s + 72))) :=
    ⟨tr,t,path,mem,live.trans running.symm,cfg,out,pos,len⟩
  exact ⟨p.recheck cond, (congrArg BitVec.toNat value).trans (heapView s).symm, conn, stream⟩

private theorem checkLate {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 152)
    (read : ValidationReads s) :
    ∃ p : ValidationPath base s 312 40 (validLimits (ConfigView s)),
      p.result.readReg64 (.gpr 9) = s.readReg64 (.gpr 9) ∧
      p.result.readReg64 (.gpr 10) = s.readReg64 (.gpr 10) ∧
      p.result.readReg64 (.gpr 11) = s.readReg64 (.gpr 11) := by
  obtain ⟨tr,t,path,mem,live,out,conn,stream,heap,regs,pos,len⟩ := lateValidation code running pc read
  exact ⟨⟨tr,t,path,mem,live.trans running.symm,regs 0 (by decide) (by decide),out,pos,len⟩,
    conn, stream, heap⟩

private def activeWords (s : State) (c : Config) : Prop :=
  (s.readReg64 (.gpr 9)).toNat = c.connections ∧
  (s.readReg64 (.gpr 10)).toNat = c.streams ∧
  (s.readReg64 (.gpr 11)).toNat = c.heapBytes

set_option maxHeartbeats 800000 in
private theorem checkCountsThroughFinish {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 68)
    (read : ValidationReads s) :
    ∃ p : ValidationPath base s 312 61 (validStateCounts (ConfigView s) ∧ validLimits (ConfigView s)),
      (validStateCounts (ConfigView s) ∧ validLimits (ConfigView s)) →
        activeWords p.result (ConfigView s) := by
  obtain ⟨c, conn⟩ := checkConnections code running pc read
  have whole : (validStateCounts (ConfigView s) ∧ validLimits (ConfigView s)) ↔
      countBounds (ConfigView s) ∧ streamBounds (ConfigView s) ∧
      heapBounds (ConfigView s) ∧ validLimits (ConfigView s) := by
    simp only [validStateCounts, countBounds, streamBounds, heapBounds, and_assoc]
  by_cases hc : countBounds (ConfigView s)
  · obtain ⟨r0, stream, connR⟩ := checkStreams (base := base) (s := c.result)
      (by rw [c.mem]; exact code) (c.running.trans running) (c.position hc) (c.transferReads read)
    have classify : streamBounds (ConfigView c.result) ↔ streamBounds (ConfigView s) := by
      rw [c.sameConfig]
    let r := r0.recheck classify
    let frontCounts := c.progress hc r
    by_cases hs : streamBounds (ConfigView s)
    · have both : countBounds (ConfigView s) ∧ streamBounds (ConfigView s) := ⟨hc, hs⟩
      obtain ⟨h0, capacity, connH, streamH⟩ := checkHeap (base := base) (s := frontCounts.result)
        (by rw [frontCounts.mem]; exact code) (frontCounts.running.trans running)
        (frontCounts.position both) (frontCounts.transferReads read)
      have cls : heapBounds (ConfigView frontCounts.result) ↔ heapBounds (ConfigView s) := by
        rw [frontCounts.sameConfig]
      let h := h0.recheck cls
      let front := frontCounts.progress both h
      by_cases hh : heapBounds (ConfigView s)
      · have all : (countBounds (ConfigView s) ∧ streamBounds (ConfigView s)) ∧ heapBounds (ConfigView s) :=
          ⟨both, hh⟩
        obtain ⟨l0, connL, streamL, heapL⟩ := checkLate (base := base) (s := front.result)
          (by rw [front.mem]; exact code) (front.running.trans running)
          (front.position all) (front.transferReads read)
        have clsLate : validLimits (ConfigView front.result) ↔ validLimits (ConfigView s) := by
          rw [front.sameConfig]
        let l := l0.recheck clsLate
        let finalPath := front.progress all l
        have combine : (((countBounds (ConfigView s) ∧ streamBounds (ConfigView s)) ∧ heapBounds (ConfigView s)) ∧
            validLimits (ConfigView s)) ↔ (validStateCounts (ConfigView s) ∧ validLimits (ConfigView s)) := by
          rw [whole]
          simp only [and_assoc]
        have counts : activeWords l0.result (ConfigView s) := by
          have firstConn : (frontCounts.result.readReg64 (.gpr 9)).toNat = (ConfigView s).connections :=
            (congrArg BitVec.toNat connR).trans conn
          have firstStream : (frontCounts.result.readReg64 (.gpr 10)).toNat = (ConfigView s).streams :=
            stream.trans (congrArg Config.streams c.sameConfig)
          have firstHeap : (front.result.readReg64 (.gpr 11)).toNat = (ConfigView s).heapBytes :=
            capacity.trans (congrArg Config.heapBytes frontCounts.sameConfig)
          exact ⟨(congrArg BitVec.toNat connL).trans ((congrArg BitVec.toNat connH).trans firstConn),
            (congrArg BitVec.toNat streamL).trans ((congrArg BitVec.toNat streamH).trans firstStream),
            (congrArg BitVec.toNat heapL).trans firstHeap⟩
        exact ⟨finalPath.recheck combine, fun _ => counts⟩
      · have bad : ¬ (validStateCounts (ConfigView s) ∧ validLimits (ConfigView s)) := fun x => hh (whole.mp x).2.2.1
        exact ⟨front.stopped (fun x => hh x.2) 312 40 _ bad, fun h => False.elim (bad h)⟩
    · have bad : ¬ (validStateCounts (ConfigView s) ∧ validLimits (ConfigView s)) := fun x => hs (whole.mp x).2.1
      exact ⟨frontCounts.stopped (fun x => hs x.2) 312 51 _ bad, fun h => False.elim (bad h)⟩
  · have bad : ¬ (validStateCounts (ConfigView s) ∧ validLimits (ConfigView s)) := fun x => hc (whole.mp x).1
    exact ⟨c.stopped hc 312 56 _ bad, fun h => False.elim (bad h)⟩


private def headerValid (c : Config) := configPrefix ≤ c.size ∧ c.version = 1
private def keyValid (c : Config) := c.keyType = 1 ∨ c.keyType = 2
private instance (c : Config) : Decidable (headerValid c) := by unfold headerValid; infer_instance
private instance (c : Config) : Decidable (keyValid c) := by unfold keyValid; infer_instance

private theorem checkHeader {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 24)
    (read : ValidationReads s) :
    Nonempty (ValidationPath base s 48 6 (headerValid (ConfigView s))) := by
  obtain ⟨tr,t,path,mem,live,cfg,out,pos,len⟩ := headerWords code running pc (read 0 (by decide)) (read 8 (by decide))
  let bytes := byteAt s (configPtr s)
  let p : ValidationPath base s 48 6 (configPrefix ≤ readWord bytes 0 ∧ readWord bytes 8 = 1) :=
    ⟨tr,t,path,mem,live.trans running.symm,cfg,out,pos,len⟩
  have determines : (configPrefix ≤ readWord bytes 0 ∧ readWord bytes 8 = 1) ↔ headerValid (ConfigView s) := by
    simp only [headerValid, ConfigView, config, bytes]
  exact ⟨p.recheck determines⟩

private theorem checkKey {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 48)
    (read : ValidationReads s) :
    Nonempty (ValidationPath base s 68 5 (keyValid (ConfigView s))) := by
  obtain ⟨tr,t,path,mem,live,cfg,out,pos,len⟩ := keyTypeCheck code running pc (read 16 (by decide))
  let bytes := byteAt s (configPtr s)
  let p : ValidationPath base s 68 5 (readWord bytes 16 = 1 ∨ readWord bytes 16 = 2) :=
    ⟨tr,t,path,mem,live.trans running.symm,cfg,out,pos,len⟩
  have determines : (readWord bytes 16 = 1 ∨ readWord bytes 16 = 2) ↔ keyValid (ConfigView s) := by
    simp only [keyValid, ConfigView, config, bytes]
  exact ⟨p.recheck determines⟩

set_option maxHeartbeats 800000 in
private theorem afterExtents {base : Address} {s : State}
    (code : HasImage base s.mem) (running : s.status = .Running) (pc : s.pc = base + 24)
    (read : ValidationReads s) :
    ∃ p : ValidationPath base s 312 72 (valid (ConfigView s)),
      valid (ConfigView s) → activeWords p.result (ConfigView s) := by
  obtain ⟨header⟩ := checkHeader code running pc read
  have parts : valid (ConfigView s) ↔ headerValid (ConfigView s) ∧ keyValid (ConfigView s) ∧
      (validStateCounts (ConfigView s) ∧ validLimits (ConfigView s)) := by
    simp only [valid_parts, headerValid, keyValid, and_assoc]
  by_cases legal : headerValid (ConfigView s)
  · obtain ⟨k⟩ := checkKey (base := base) (s := header.result)
      (by rw [header.mem]; exact code) (header.running.trans running)
      (header.position legal) (header.transferReads read)
    have keyClass : keyValid (ConfigView header.result) ↔ keyValid (ConfigView s) := by
      rw [header.sameConfig]
    let key := k.recheck keyClass
    let completeHeader := header.progress legal key
    by_cases known : keyValid (ConfigView s)
    · have both : headerValid (ConfigView s) ∧ keyValid (ConfigView s) := ⟨legal, known⟩
      obtain ⟨remaining, data⟩ := checkCountsThroughFinish (base := base) (s := completeHeader.result)
        (by rw [completeHeader.mem]; exact code) (completeHeader.running.trans running)
        (completeHeader.position both) (completeHeader.transferReads read)
      let physical := completeHeader.progress both remaining
      have classify : ((headerValid (ConfigView s) ∧ keyValid (ConfigView s)) ∧
          (validStateCounts (ConfigView completeHeader.result) ∧ validLimits (ConfigView completeHeader.result))) ↔
          valid (ConfigView s) := by rw [completeHeader.sameConfig, parts, and_assoc]
      refine ⟨physical.recheck classify, fun good => ?_⟩
      have goodCounts := (parts.mp good).2.2
      have back := congrArg (fun c => validStateCounts c ∧ validLimits c) completeHeader.sameConfig
      have words := data (Eq.mpr back goodCounts)
      exact Eq.mp (congrArg (activeWords remaining.result) completeHeader.sameConfig) words
    · have rejection : ¬valid (ConfigView s) := fun v => known (parts.mp v).2.1
      exact ⟨completeHeader.stopped (fun b => known b.2) 312 61 _ rejection, fun v => False.elim (rejection v)⟩
  · have rejection : ¬valid (ConfigView s) := fun v => legal (parts.mp v).1
    exact ⟨header.stopped legal 312 66 _ rejection, fun v => False.elim (rejection v)⟩

/-- For physically sufficient buffers, the linked ARM64 validation checks
all configuration rules before the first result calculation. -/
theorem completeValidation {os : OS} {load : Load os.profile} {s : State}
    (entry : Entry os load s) (room : resultSize ≤ (key os load s).outputExtent)
    (sized : configPrefix ≤ (key os load s).configExtent) :
    ∃ trace t, BeforeReturn (program load.actualEntry) s trace t ∧
      t.mem = s.mem ∧ t.status = .Running ∧ outputPtr t = outputPtr s ∧
      t.pc = load.actualEntry + (if valid (ConfigView s) then 312 else 384) ∧
      trace.length ≤ 78 ∧ (valid (ConfigView s) → activeWords t (ConfigView s)) := by
  obtain ⟨xs, mid, start, mem, running, ptr, out, pc, len⟩ := beginValidation entry room sized
  have readable : ValidationReads mid := by
    intro off h
    rw [mem, ptr]
    apply entry.configReadable
    unfold configPrefix at sized
    omega
  have inputs : ConfigView mid = ConfigView s := by
    unfold ConfigView
    rw [ptr]
    congr 1
    funext i
    simp only [byteAt, mem]
  obtain ⟨p, data⟩ := afterExtents (base := load.actualEntry) (s := mid)
    (by rw [mem]; exact entry.code) running pc readable
  refine ⟨xs ++ p.trace, p.result, start.join p.path, p.mem.trans mem, p.running.trans running,
    p.outputAddress.trans out, ?_, ?_, ?_⟩
  · rw [p.pc, inputs]
    rfl
  · rw [List.length_append, len]
    exact Nat.add_le_add_left p.length 6
  · intro good
    have same := data (Eq.mpr (congrArg valid inputs) good)
    exact Eq.mp (congrArg (activeWords p.result) inputs) same


private def finalMemory (s : State) : Outcome → Memory
  | .layout result =>
    let p := outputPtr s
    let a := s.mem.write64 (p + 0) (BitVec.ofNat 64 result.stateSize)
    let b := a.write64 (p + 8) (BitVec.ofNat 64 result.connectionOffset)
    let c := b.write64 (p + 16) (BitVec.ofNat 64 result.streamOffset)
    c.write64 (p + 24) (BitVec.ofNat 64 result.heapOffset)
  | _ => s.mem

private theorem wordOfNat (x : Address) (n : Nat) (eq : x.toNat = n) : x = BitVec.ofNat 64 n := by
  rw [← eq]
  apply BitVec.eq_of_toNat_eq
  simp

private theorem containsAt (r : Quic.Baseline.Region) (valid : r.Valid) (i : Nat) (hi : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  unfold Quic.Baseline.Region.Valid at valid
  have small : i < 2^64 := by omega
  have bounded : r.base.toNat + i < 2^64 := by omega
  unfold Quic.Baseline.Region.Contains
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt bounded]
  omega

private theorem disjointAddresses {base out : Address} {left right : Nat}
    (leftValid : (Quic.Baseline.Region.mk base left).Valid)
    (rightValid : (Quic.Baseline.Region.mk out right).Valid)
    (disjoint : (Quic.Baseline.Region.mk out right).Disjoint ⟨base, left⟩)
    (i j : Nat) (hi : i < left) (hj : j < right) :
    base + BitVec.ofNat 64 i ≠ out + BitVec.ofNat 64 j := by
  intro equal
  have code := containsAt ⟨base, left⟩ leftValid i hi
  have dest := containsAt ⟨out, right⟩ rightValid j hj
  exact disjoint _ dest (Eq.mp (congrArg (Quic.Baseline.Region.mk base left).Contains equal) code)

private theorem separated {os : OS} {load : Load os.profile} {s : State}
    (h : Entry os load s) (room : resultSize ≤ (key os load s).outputExtent) :
    ∀ i j, i < 392 → j < 32 →
      load.actualEntry + BitVec.ofNat 64 i ≠ outputPtr s + BitVec.ofNat 64 j := by
  intro i j hi hj
  exact disjointAddresses (left := armImage.length) (right := (key os load s).outputExtent)
    h.codeExtent h.outputExtent h.outputCode i j hi (Nat.lt_of_lt_of_le hj room)

private def ReadsFit (os : OS) (load : Load os.profile) (s : State) (trace : List Observation) : Prop :=
  let k := key os load s
  ∀ o ∈ trace, ∀ e ∈ o.reads, e.kind = .read ∧
    (Fits ⟨k.configBase, min k.configExtent configPrefix⟩ e ∨ Fits ⟨k.extentBase, 16⟩ e)

private def StoresFit (os : OS) (load : Load os.profile) (s : State) (trace : List Observation) : Prop :=
  let k := key os load s
  ∀ o ∈ trace, ∀ e ∈ o.writes, e.kind = .write ∧
    Fits ⟨k.outputBase, min k.outputExtent resultSize⟩ e

private theorem intervalFits {base : Address} {size offset width : Nat} {access : Access}
    (region : (Quic.Baseline.Region.mk base size).Valid)
    (inside : offset + width ≤ size) (positive : 0 < width) :
    Fits ⟨base,size⟩ ⟨access, base + BitVec.ofNat 64 offset, width⟩ := by
  change base.toNat + size ≤ 2^64 at region
  have small : offset < 2^64 := by omega
  have sum : base.toNat + offset < 2^64 := by omega
  unfold Fits
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt sum]
  omega

private theorem extentReadFits {os : OS} {load : Load os.profile} {s : State} {e : Event}
    (entry : Entry os load s) (kind : e.kind = .read)
    (offset : e.address = extentPtr s ∨ e.address = extentPtr s + 8) (width : e.width = 8) :
    Fits ⟨(key os load s).extentBase,16⟩ e := by
  obtain ⟨access,addr,n⟩ := e
  change access = .read at kind
  change n = 8 at width
  subst access n
  change addr = extentPtr s ∨ addr = extentPtr s + 8 at offset
  rcases offset with rfl | rfl
  · have eq : extentPtr s + BitVec.ofNat 64 0 = extentPtr s := BitVec.add_zero _
    rw [← eq]
    exact intervalFits entry.extentExtent (by decide) (by decide)
  · exact intervalFits (offset := 8) entry.extentExtent (by decide) (by decide)

private theorem fitExtentReads {os : OS} {load : Load os.profile} {s : State} {trace}
    (entry : Entry os load s) (reads : ExtentReadsOnly s trace) : ReadsFit os load s trace := by
  intro o present e member
  have ⟨kind,address,width⟩ := reads o present e member
  exact ⟨kind, Or.inr (extentReadFits entry kind address width)⟩

private theorem shrinkRegion (base : Address) (small large : Nat) (h : small ≤ large)
    (region : (Quic.Baseline.Region.mk base large).Valid) :
    (Quic.Baseline.Region.mk base small).Valid := by
  unfold Quic.Baseline.Region.Valid at *
  dsimp only at *
  omega

private theorem fitAllReads {os : OS} {load : Load os.profile} {s : State} {trace}
    (entry : Entry os load s) (room : configPrefix ≤ (key os load s).configExtent)
    (reads : ReadPorts s trace) : ReadsFit os load s trace := by
  intro o present e member
  have ⟨kind,which⟩ := reads o present e member
  refine ⟨kind,?_⟩
  rcases which with ⟨offset,site,address,width⟩ | ⟨address,width⟩
  · left
    obtain ⟨access,addr,n⟩ := e
    change access = .read at kind
    change n = 8 at width
    change addr = configPtr s + BitVec.ofNat 64 offset at address
    subst access n addr
    change Fits ⟨configPtr s, min (key os load s).configExtent configPrefix⟩
      ⟨.read, configPtr s + BitVec.ofNat 64 offset, 8⟩
    rw [Nat.min_eq_right room]
    have inside : offset + 8 ≤ configPrefix := by
      simp only [configOffsets, List.mem_cons, List.not_mem_nil, or_false] at site
      have size : configPrefix = 192 := rfl
      omega
    exact intervalFits (shrinkRegion (configPtr s) _ _ room entry.configExtent) inside (by decide)
  · exact Or.inr (extentReadFits entry kind address width)

private theorem fitNoStores {os : OS} {load : Load os.profile} {s : State} {trace}
    (none : NoWrites trace) : StoresFit os load s trace := by
  intro o present e write
  rw [none o present] at write
  cases write

private theorem fitStores {os : OS} {load : Load os.profile} {s : State} {trace}
    (entry : Entry os load s) (room : resultSize ≤ (key os load s).outputExtent)
    (writes : WritePorts (outputPtr s) trace) : StoresFit os load s trace := by
  intro o present e member
  obtain ⟨offset,inside,rfl⟩ := writes o present e member
  refine ⟨rfl,?_⟩
  change Fits ⟨outputPtr s, min (key os load s).outputExtent resultSize⟩
    ⟨.write, outputPtr s + BitVec.ofNat 64 offset, 8⟩
  rw [Nat.min_eq_right room]
  exact intervalFits (shrinkRegion (outputPtr s) _ _ room entry.outputExtent) inside (by decide)

/-- Every admitted ARM64 call has a complete fetched execution with the
reference status and exact memory effect. -/
private theorem replayScoped (os : OS) (load : Load os.profile) (s : State) (entry : Entry os load s) :
    ∃ trace t, Scoped load.actualEntry s trace t ∧ trace.length ≤ words.length ∧
      configPtr t = BitVec.ofNat 64 (status ((registered os).reference load s)) ∧
      t.mem = finalMemory s ((registered os).reference load s) ∧
      ReadsFit os load s trace ∧ StoresFit os load s trace := by
  let k := key os load s
  have scope : words.length = 98 := by decide
  by_cases small : k.outputExtent < resultSize
  · obtain ⟨trace,t,run,len,mem,err,_,reads,writes,_⟩ := small_execution_scoped entry small
    have ref : (registered os).reference load s = .small := by
      change evaluate k.configExtent k.outputExtent (byteAt s (configPtr s)) = _
      unfold evaluate
      rw [if_pos small]
    refine ⟨trace,t,run, ?_, ?_, ?_, fitExtentReads entry reads, fitNoStores writes⟩
    · rw [scope, len]
      decide
    · rw [ref]
      exact err
    · rw [ref]
      exact mem
  have room : resultSize ≤ k.outputExtent := Nat.not_lt.mp small
  by_cases short : k.configExtent < configPrefix
  · obtain ⟨trace,t,run,len,mem,err,_,reads,writes,_⟩ := short_config_execution_scoped entry room short
    have ref : (registered os).reference load s = .invalid := by
      change evaluate k.configExtent k.outputExtent (byteAt s (configPtr s)) = _
      unfold evaluate
      rw [if_neg small, if_pos short]
    refine ⟨trace,t,run, ?_, ?_, ?_, fitExtentReads entry reads, fitNoStores writes⟩
    · rw [scope, len]
      decide
    · rw [ref]
      exact err
    · rw [ref]
      exact mem
  have inRoom : configPrefix ≤ k.configExtent := Nat.not_lt.mp short
  obtain ⟨xs,mid,pre,mem,live,out,pc,len,counts⟩ := completeValidation entry room inRoom
  have image : HasImage load.actualEntry mid.mem := by rw [mem]; exact entry.code
  let c := ConfigView s
  have evaluation : (registered os).reference load s =
      (if valid c then .layout (calculate c) else .invalid) := by
    change evaluate k.configExtent k.outputExtent (byteAt s (configPtr s)) = _
    unfold evaluate
    rw [if_neg small, if_neg short]
    rfl
  change mid.pc = load.actualEntry + (if valid c then 312 else 384) at pc
  by_cases spec : valid c
  · have atArithmetic : mid.pc = load.actualEntry + 312 := by simpa only [if_pos spec] using pc
    let x := mid.readReg64 (.gpr 9)
    let y := mid.readReg64 (.gpr 10)
    let z := mid.readReg64 (.gpr 11)
    obtain ⟨conn,stream,heap⟩ := counts spec
    have writable : ∀ i, i ∈ ([0,8,16,24] : List Nat) →
        mid.mem.canWrite (outputPtr mid + BitVec.ofNat 64 i) 8 = true := by
      intro i site
      rw [mem, out]
      apply entry.outputWritable
      have room' : 32 ≤ (key os load s).outputExtent := room
      simp only [List.mem_cons, List.not_mem_nil, or_false] at site
      omega
    have apart : ∀ i j, i < 392 → j < 32 →
        load.actualEntry + BitVec.ofNat 64 i ≠ outputPtr mid + BitVec.ofNat 64 j := by
      rw [out]
      exact separated entry room
    obtain ⟨ys,t,tail,tailLen,writes,passed,ports⟩ :=
      successfulSuffix (nconn := x) (nstream := y) (heapSize := z) image live atArithmetic entry.codeExtent
        rfl rfl rfl writable apart
    have reference : (registered os).reference load s = .layout (calculate c) := by
      rw [evaluation, if_pos spec]
    have ⟨streamExact,heapExact,totalExact⟩ := calculation_exact c spec x y z conn stream heap
    refine ⟨xs ++ ys, t, pre.thenScoped tail, ?_, ?_, ?_, ?_, ?_⟩
    · rw [scope, List.length_append, tailLen]
      omega
    · rw [reference]
      exact passed
    · rw [reference]
      unfold finalMemory
      rw [mem, out, wordOfNat _ _ streamExact, wordOfNat _ _ heapExact, wordOfNat _ _ totalExact] at writes
      exact writes
    · exact fitAllReads entry inRoom ((pre.thenScoped tail).readPorts entry.codeExtent)
    · have loc : mid.pc.toNat = load.actualEntry.toNat + 312 := by
        rw [atArithmetic, ← show BitVec.ofNat 64 312 = 312 from rfl, offsetNat _ entry.codeExtent (by decide)]
      have limit : mid.pc.toNat ≤ load.actualEntry.toNat + 348 := by omega
      have none := pre.noWritesOutsideStores live entry.codeExtent (Or.inl limit)
      rw [out] at ports
      exact fitStores entry room ((none.ports _).append ports)
  · have atInvalid : mid.pc = load.actualEntry + 384 := by simpa only [if_neg spec] using pc
    obtain ⟨ys,t,tail,tailLen,unmodified,_,err,suffixNone⟩ := invalidSuffix image live atInvalid
    have reference : (registered os).reference load s = .invalid := by rw [evaluation, if_neg spec]
    refine ⟨xs ++ ys, t, pre.thenScoped tail, ?_, ?_, ?_, ?_, ?_⟩
    · rw [scope, List.length_append, tailLen]
      omega
    · rw [reference]
      exact err
    · rw [reference]
      exact unmodified.trans mem
    · exact fitAllReads entry inRoom ((pre.thenScoped tail).readPorts entry.codeExtent)
    · have loc : mid.pc.toNat = load.actualEntry.toNat + 384 := by
        rw [atInvalid, ← show BitVec.ofNat 64 384 = 384 from rfl, offsetNat _ entry.codeExtent (by decide)]
      have limit : load.actualEntry.toNat + 372 < mid.pc.toNat := by omega
      have none := pre.noWritesOutsideStores live entry.codeExtent (Or.inr limit)
      apply fitNoStores
      intro o member
      rcases List.mem_append.mp member with h | h
      · exact none o h
      · exact suffixNone o h


theorem replayReference (os : OS) (load : Load os.profile) (s : State) (entry : Entry os load s) :
    ∃ trace t, Fetched (program load.actualEntry) s trace t ∧ trace.length ≤ words.length ∧
      configPtr t = BitVec.ofNat 64 (status ((registered os).reference load s)) ∧
      t.mem = finalMemory s ((registered os).reference load s) := by
  obtain ⟨trace,t,run,len,stat,mem,_,_⟩ := replayScoped os load s entry
  exact ⟨trace,t,run.fetched,len,stat,mem⟩

theorem replayABI (os : OS) :
    (registered os).All fun load s _ t => (registered os).returned load s t := by
  intro load s trace t entry execution
  obtain ⟨xs, u, run, _⟩ := replayScoped os load s entry
  obtain ⟨_,rfl⟩ := fetched_deterministic run.fetched execution
  obtain ⟨frame, pc, live⟩ := run.abi
  have coreEq := frame.core
  have stackEq : u.sp = s.sp := by
    have h := congrArg State.sp coreEq
    exact h
  have sourceLive : s.status = .Running := entry.running
  have saved : ambient u = ambient s := by
    have l : core u = ambient u := by unfold core ambient; rw [live]
    have r : core s = ambient s := by unfold core ambient; rw [sourceLive]
    exact l.symm.trans (coreEq.trans r)
  refine ⟨pc.trans entry.link, stackEq, live, saved, ?_⟩
  intro r callee
  apply frame.protectedRegs
  rcases callee with rfl | h
  · decide
  · omega

private def writeWords (m : Memory) (p : Address) : List Address → Memory
  | [] => m
  | v :: rest => writeWords (m.write64 p v) (p + 8) rest

private theorem readWordByte (m : Memory) (p w : Address) (i : Nat) (hi : i < 8) :
    (m.write64 p w).read8 (p + BitVec.ofNat 64 i) = w.extractLsb' (8 * i) 8 := by
  have small : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases small with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Memory.write64, Memory.write8, Memory.read8, BitVec.extractLsb'] <;> rfl

private theorem wordPerms (m : Memory) (p : Address) (xs : List Address) :
    (writeWords m p xs).perm = m.perm := by
  induction xs generalizing m p with
  | nil => rfl
  | cons x rest ih =>
    rw [writeWords, ih]
    funext a
    exact write64_perm m p a x

private theorem shiftOffset (p : Address) (i : Nat) :
    (p + 8) + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i + 8) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 i)]
  rfl

private theorem wordsFrame (m : Memory) (p a : Address) (xs : List Address)
    (outside : ∀ i, i < xs.length * 8 → a ≠ p + BitVec.ofNat 64 i) :
    (writeWords m p xs).read8 a = m.read8 a := by
  induction xs generalizing m p with
  | nil => rfl
  | cons x rest ih =>
    rw [writeWords, ih]
    · unfold Memory.read8
      rw [stableCell m p a x]
      intro i hi
      exact outside i (by simp; omega)
    · intro i hi
      rw [shiftOffset]
      exact outside (i + 8) (by simp; omega)

private theorem unequalOffsets (p : Address) (i j : Nat) (hi : i < 2^64) (hj : j < 2^64)
    (different : i ≠ j) : p + BitVec.ofNat 64 i ≠ p + BitVec.ofNat 64 j := by
  intro same
  have cancel := congrArg (fun x : Address => x - p) same
  simp only [BitVec.add_comm p, BitVec.add_sub_cancel] at cancel
  apply different
  have nats := congrArg BitVec.toNat cancel
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] using nats

private theorem wordsByte (m : Memory) (p : Address) (xs : List Address) (i : Nat)
    (inside : i < xs.length * 8) (valid : xs.length * 8 ≤ 2^64) :
    (writeWords m p xs).read8 (p + BitVec.ofNat 64 i) =
      xs[i / 8]!.extractLsb' (8 * (i % 8)) 8 := by
  induction xs generalizing m p i with
  | nil => simp at inside
  | cons w rest ih =>
    by_cases head : i < 8
    · rw [writeWords, wordsFrame]
      · simpa only [Nat.div_eq_of_lt head, Nat.mod_eq_of_lt head, List.getElem!_cons_zero] using
          readWordByte m p w i head
      · intro j hj
        rw [shiftOffset]
        exact unequalOffsets p i (j+8) (by omega) (by simp at valid; omega) (by omega)
    · have small : i - 8 < rest.length * 8 := by simp at inside; omega
      have within : rest.length * 8 ≤ 2^64 := by simp at valid; omega
      have addr : p + BitVec.ofNat 64 i = (p + 8) + BitVec.ofNat 64 (i - 8) := by
        rw [shiftOffset, show i - 8 + 8 = i by omega]
      have div : i / 8 = (i - 8) / 8 + 1 := by omega
      have rem : i % 8 = (i - 8) % 8 := by omega
      rw [writeWords, addr, ih _ _ _ small within, div, rem]
      rfl

private def resultWords (r : Result) : List Address :=
  [BitVec.ofNat 64 r.stateSize, BitVec.ofNat 64 r.connectionOffset,
    BitVec.ofNat 64 r.streamOffset, BitVec.ofNat 64 r.heapOffset]

private theorem layoutWrites (s : State) (r : Result) :
    finalMemory s (.layout r) = writeWords s.mem (outputPtr s) (resultWords r) := by
  simp [finalMemory, writeWords, resultWords, BitVec.add_assoc, BitVec.reduceAdd]

private theorem toLE_extract (v : Address) (j : Nat) (h : j < 8) :
    (EthLib.Base.ByteOrder.toLE 8 v.toNat).getD j 0 =
      UInt8.ofBitVec (v.extractLsb' (8*j) 8) := by
  apply UInt8.toNat_inj.mp
  simp [EthLib.Base.ByteOrder.toLE, Vector.getD, h, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]

private theorem evaluateLayoutData (input output : Nat) (bytes : Bytes) (r : Result)
    (ref : evaluate input output bytes = .layout r) :
    ∃ c, valid c ∧ r = calculate c := by
  let c := config bytes
  by_cases shortOutput : output < resultSize
  · simp only [evaluate, shortOutput, if_true, reduceCtorEq] at ref
  · by_cases shortInput : input < configPrefix
    · simp only [evaluate, shortOutput, if_false, shortInput, if_true, reduceCtorEq] at ref
    · by_cases pass : valid c
      · have h : Outcome.layout (calculate c) = .layout r := by
          simpa only [evaluate, shortOutput, shortInput, if_false, if_true, show valid (config bytes) from pass]
            using ref
        exact ⟨c, pass, (Outcome.layout.inj h).symm⟩
      · simp only [evaluate, shortOutput, shortInput, if_false,
          show ¬valid (config bytes) from pass, reduceCtorEq] at ref

private theorem referenceLayoutDefined (os : OS) (load : Load os.profile) (s : State) (r : Result)
    (ref : (registered os).reference load s = .layout r) :
    r.stateSize < 2^64 ∧ r.connectionOffset < 2^64 ∧ r.streamOffset < 2^64 ∧ r.heapOffset < 2^64 := by
  let k := key os load s
  obtain ⟨c, pass, rfl⟩ := evaluateLayoutData k.configExtent k.outputExtent (byteAt s (configPtr s)) r ref
  obtain ⟨conn,stream,_,heap,total⟩ := layoutBounds c pass
  exact ⟨total, by omega, by omega, by omega⟩

private theorem resultByteCorrect (r : Result) (i : Nat)
    (within : i < 32)
    (bounds : r.stateSize < 2^64 ∧ r.connectionOffset < 2^64 ∧ r.streamOffset < 2^64 ∧ r.heapOffset < 2^64) :
    UInt8.ofBitVec ((resultWords r)[i / 8]!.extractLsb' (8 * (i % 8)) 8) = resultByte r i := by
  have j := Nat.mod_lt i (by decide : 0 < 8)
  have slots : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 := by omega
  obtain ⟨a,b,c,d⟩ := bounds
  rcases slots with s | s | s | s <;> simp only [resultWords, resultByte, s]
  · rw [← toLE_extract _ _ j]
    simp [Nat.mod_eq_of_lt a]
  · rw [← toLE_extract _ _ j]
    simp [Nat.mod_eq_of_lt b]
  · rw [← toLE_extract _ _ j]
    simp [Nat.mod_eq_of_lt c]
  · rw [← toLE_extract _ _ j]
    simp [Nat.mod_eq_of_lt d]

/-- Every complete fetched ARM64 execution returns the reference status,
preserves output on failure, and publishes exactly the reference bytes on success. -/
theorem replayOutput (os : OS) (load : Load os.profile) (s t : State) (trace : List Observation)
    (entry : Entry os load s) (execution : Fetched (program load.actualEntry) s trace t) :
    (registered os).output load s t ((registered os).reference load s) := by
  obtain ⟨xs,target,run,_,_,same⟩ := replayReference os load s entry
  obtain ⟨_,rfl⟩ := fetched_deterministic run execution
  have memory := same
  generalize law : (registered os).reference load s = outcome at memory ⊢
  cases outcome with
  | small =>
    change target.mem = s.mem at memory
    change (∀ a : Address, _ → some (UInt8.ofBitVec (target.mem.read8 a)) =
      some (UInt8.ofBitVec (s.mem.read8 a))) ∧ target.mem.perm = s.mem.perm ∧ True
    rw [memory]
    simp
  | invalid =>
    change target.mem = s.mem at memory
    change (∀ a : Address, _ → some (UInt8.ofBitVec (target.mem.read8 a)) =
      some (UInt8.ofBitVec (s.mem.read8 a))) ∧ target.mem.perm = s.mem.perm ∧ True
    rw [memory]
    simp
  | layout r =>
    rw [layoutWrites] at memory
    change (∀ a : Address, (∀ i, i < 32 → a ≠ outputPtr s + BitVec.ofNat 64 i) →
      some (UInt8.ofBitVec (target.mem.read8 a)) = some (UInt8.ofBitVec (s.mem.read8 a))) ∧
      target.mem.perm = s.mem.perm ∧
      (∀ i, i < 32 → some (UInt8.ofBitVec (target.mem.read8 (outputPtr s + BitVec.ofNat 64 i))) =
        some (resultByte r i))
    rw [memory]
    refine ⟨?_, wordPerms _ _ _, ?_⟩
    · intro a apart
      rw [wordsFrame s.mem (outputPtr s) a (resultWords r) apart]
    · intro i within
      rw [wordsByte s.mem (outputPtr s) (resultWords r) i within (by change 32 ≤ 2^64; decide), resultByteCorrect r i within (referenceLayoutDefined os load s r law)]

theorem replayLoading (os : OS) : LoadPreserved os.profile := by
  intro load
  rw [load.callIdentity, load.entryIdentity, BitVec.add_assoc, BitVec.add_comm load.slide, ← BitVec.add_assoc, load.linkedTarget]

theorem replayStatus (os : OS) :
    (registered os).All fun load s _ t =>
      (registered os).statusWord t = some (BitVec.ofNat 64 (status ((registered os).reference load s))) := by
  intro load s trace t entry execution
  obtain ⟨_,_,run,_,statusWord,_⟩ := replayReference os load s entry
  obtain ⟨_,rfl⟩ := fetched_deterministic execution run
  exact congrArg some statusWord

theorem replayCapacity (os : OS) :
    (registered os).All fun load s _ t =>
      (registered os).statusWord t = some 1 ↔ (key os load s).outputExtent < resultSize := by
  intro load s trace t entry execution
  rw [replayStatus os load s trace t entry execution]
  let k := key os load s
  change some (BitVec.ofNat 64 (status (evaluate k.configExtent k.outputExtent _))) = some 1 ↔
    k.outputExtent < resultSize
  by_cases short : k.outputExtent < resultSize
  · simp only [evaluate, short, if_true, status]
    decide
  · rw [evaluate, if_neg short]
    split
    · simp [status, short]
    · let bytes := (registered os).configBytes s
      by_cases pass : valid (config bytes)
      · simp only [show valid (config ((registered os).configBytes s)) from pass, if_pos, status, short]
        decide
      · simp only [show ¬valid (config ((registered os).configBytes s)) from pass, if_false, status, short]
        decide

theorem replayRollback (os : OS) :
    (registered os).All fun _ s _ t => (registered os).statusWord t ≠ some 0 →
      (∀ a, (registered os).read t a = (registered os).read s a) ∧ (registered os).memoryFrame s t := by
  intro load s trace t entry execution failed
  obtain ⟨_,_,run,_,statusWord,mem⟩ := replayReference os load s entry
  obtain ⟨_,rfl⟩ := fetched_deterministic execution run
  generalize value : (registered os).reference load s = outcome at mem statusWord
  cases outcome with
  | layout r =>
    exact (failed (congrArg some statusWord)).elim
  | small | invalid =>
    change t.mem = s.mem at mem
    have bytes (a : Address) : t.mem.read8 a = s.mem.read8 a :=
      congrArg (fun (m : Memory) => m.read8 a) mem
    exact ⟨fun a => congrArg (fun b => some (UInt8.ofBitVec b)) (bytes a),
      congrArg Memory.perm mem⟩

theorem replayBound (os : OS) :
    (registered os).All fun _ _ trace _ => trace.length ≤ (registered os).steps := by
  intro load s trace t entry execution
  obtain ⟨xs,_,run,bound,_,_⟩ := replayReference os load s entry
  obtain ⟨rfl,_⟩ := fetched_deterministic execution run
  exact bound

theorem replayFetchFootprint (os : OS) :
    (registered os).All fun load _ trace _ => FetchFootprint load.actualEntry trace := by
  intro load s trace t entry execution
  obtain ⟨_,_,run,_⟩ := replayScoped os load s entry
  obtain ⟨rfl,_⟩ := fetched_deterministic execution run.fetched
  exact run.fetchFootprint entry.codeExtent

theorem replayAllowedReads (os : OS) :
    (registered os).All fun load s trace _ => (registered os).allowedReads load s trace := by
  intro load s trace t entry execution
  obtain ⟨_,_,run,_⟩ := replayScoped os load s entry
  obtain ⟨rfl,_⟩ := fetched_deterministic execution run.fetched
  intro o present e read
  obtain ⟨_, port⟩ := run.readPorts entry.codeExtent o present e read
  rcases port with config | extent
  · exact Or.inl config
  · exact Or.inr (Or.inl extent)

theorem replayFootprint (os : OS) :
    (registered os).All fun load s trace _ => Footprint os.profile armImage (key os load s) trace := by
  intro load s trace t entry execution
  obtain ⟨_,_,run,_,_,_,reads,writes⟩ := replayScoped os load s entry
  obtain ⟨rfl,_⟩ := fetched_deterministic execution run.fetched
  intro o member
  refine ⟨run.fetchFootprint entry.codeExtent o member, ?_, writes o member⟩
  intro e seen
  obtain ⟨kind, port⟩ := reads o member e seen
  exact ⟨kind, port.elim Or.inl (fun extent => Or.inr (Or.inl extent))⟩

theorem replayPublicTrace (os : OS) : (registered os).publicTrace := by
  intro load s t trace other final observations entry otherEntry traceEq execution otherExecution
  have resultExtent : (key os load s).outputExtent = (key os load other).outputExtent :=
    congrArg Public.outputExtent traceEq
  have configExtent : (key os load s).configExtent = (key os load other).configExtent :=
    congrArg Public.configExtent traceEq
  have address : extentPtr s = extentPtr other := congrArg Public.extentBase traceEq
  by_cases shortOut : (key os load s).outputExtent < resultSize
  · have otherShort : (key os load other).outputExtent < resultSize := by
      rwa [← resultExtent]
    obtain ⟨_,_,first,_,_,_,_,_,_,firstTrace⟩ := small_execution_scoped entry shortOut
    obtain ⟨_,_,second,_,_,_,_,_,_,secondTrace⟩ := small_execution_scoped otherEntry otherShort
    obtain ⟨rfl,_⟩ := fetched_deterministic execution first.fetched
    obtain ⟨rfl,_⟩ := fetched_deterministic otherExecution second.fetched
    rw [firstTrace, secondTrace, address]
  · have room := Nat.not_lt.mp shortOut
    have otherRoom : resultSize ≤ (key os load other).outputExtent := by
      rwa [← resultExtent]
    by_cases shortIn : (key os load s).configExtent < configPrefix
    · have otherShort : (key os load other).configExtent < configPrefix := by
        rwa [← configExtent]
      obtain ⟨_,_,first,_,_,_,_,_,_,firstTrace⟩ := short_config_execution_scoped entry room shortIn
      obtain ⟨_,_,second,_,_,_,_,_,_,secondTrace⟩ :=
        short_config_execution_scoped otherEntry otherRoom otherShort
      obtain ⟨rfl,_⟩ := fetched_deterministic execution first.fetched
      obtain ⟨rfl,_⟩ := fetched_deterministic otherExecution second.fetched
      rw [firstTrace, secondTrace, address]
    · obtain ⟨_,_,first,_⟩ := replayScoped os load s entry
      obtain ⟨_,_,second,_⟩ := replayScoped os load other otherEntry
      obtain ⟨rfl,_⟩ := fetched_deterministic execution first.fetched
      obtain ⟨rfl,_⟩ := fetched_deterministic otherExecution second.fetched
      exact scopedTraceLong entry otherEntry traceEq room (Nat.not_lt.mp shortIn) first second

theorem equal (os : OS) : Quic.Baseline.Equal (registered os).Requirements := by
  have output : (registered os).All fun load s _ t =>
      (registered os).output load s t ((registered os).reference load s) :=
    fun load s trace t entry run => replayOutput os load s t trace entry run
  have existsRun : ∀ load s, (registered os).admitted load s →
      ∃ trace t, (registered os).fetched load s trace t := by
    intro load s entry
    obtain ⟨trace,t,run,_⟩ := replayReference os load s entry
    exact ⟨trace,t,run⟩
  have execution := And.intro existsRun (replayBound os)
  have abi := replayABI os
  have allowed := replayAllowedReads os
  have footprints := replayFootprint os
  have traceEq := replayPublicTrace os
  have rollback := replayRollback os
  have interaction : (registered os).All fun load s trace t =>
      (registered os).allowedReads load s trace ∧ (registered os).returned load s t :=
    fun load s trace t entry run =>
      ⟨allowed load s trace t entry run, abi load s trace t entry run⟩
  have disclosure : (registered os).All fun load s trace t =>
      (registered os).allowedReads load s trace ∧
      (registered os).output load s t ((registered os).reference load s) ∧
      (registered os).statusWord t = some (BitVec.ofNat 64 (status ((registered os).reference load s))) :=
    fun load s trace t entry run =>
      ⟨allowed load s trace t entry run, output load s trace t entry run, replayStatus os load s trace t entry run⟩
  have timing : ∀ timing env load s t trace other final observations,
      (registered os).admitted load s → (registered os).admitted load other →
      (registered os).publicKey load s = (registered os).publicKey load other →
      (registered os).fetched load s trace t → (registered os).fetched load other observations final →
      timed timing env trace = timed timing env observations := by
    intro timing env load s t trace other final observations entry otherEntry same run otherRun
    rw [traceEq load s t trace other final observations entry otherEntry same run otherRun]
  exact
    { referenceStatus := replayStatus os
      sufficientCapacity := replayCapacity os
      referenceOutput := output
      priorContentsIndependent := ⟨traceEq,allowed⟩
      rollback := rollback
      commitPropagation := output
      memoryBounds := footprints
      resourceOwnership := ⟨footprints,interaction⟩
      lifetime := ⟨execution,interaction⟩
      noBorrowedPendingAccess := interaction
      cancellationSafety := interaction
      noDoubleRelease := interaction
      transferredObligations := interaction
      calleePreconditions := interaction
      callingConvention := ⟨replayLoading os,abi⟩
      concurrency := ⟨footprints,interaction⟩
      memoryOrdering := interaction
      terminationAndBounds := execution
      progressAssumptions := ⟨execution,interaction⟩
      confidentialityClassification := disclosure
      publicControlAndAddresses := traceEq
      callerConfidentialityObligations := traceEq
      timingModel := timing
      permittedDisclosure := disclosure
      otherTimingClaims := timing
      interactionReference := interaction
      effectPaths := ⟨rollback,interaction⟩
      queuedOwnership := interaction
      integrationClaims := interaction }

theorem linux_equal : LinuxExpected := equal .linux
theorem windows_equal : WindowsExpected := equal .windows
theorem macos_equal : MacosExpected := equal .macos

end Quic.Layout.ARM64
