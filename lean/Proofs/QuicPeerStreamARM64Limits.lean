import Proofs.QuicPeerStreamARM64Role

namespace Quic.PeerStream.ARM64

open Arm64
open Quic.Baseline Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def localCheckLog (p : Buffers) {m : Bytes} (r : Resources p m) : List Event :=
  [⟨p.entry + 108, 4, [(.read,connPtr r + 2152,8)]⟩,
   ⟨p.entry + 112, 4, []⟩,
   ⟨p.entry + 116, 4, []⟩]

theorem localCheck {limit : Address} (given : BitVec.ofNat 64 (param a.input 2152) = limit) (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 108)
    (status : reg s 0 = 0) (null : reg s 10 = 0)
    (id : reg s 20 = BitVec.ofNat 64 a.input.id.val) (ord : reg s 21 = BitVec.ofNat 64 (ordinal a.input)) :
    ∃ t, Runs a (localCheckLog (buffers a) a.input) s t ∧ Control a (original a) t ∧
      t.mem = s.mem ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 (if BitVec.ofNat 64 (ordinal a.input) < limit then 232 else 120) ∧
      reg t 0 = 0 ∧
      reg t 10 = 0 ∧
      reg t 20 = BitVec.ofNat 64 a.input.id.val ∧
      reg t 21 = BitVec.ofNat 64 (ordinal a.input) := by
  have cell : Field a.b (bytes s.mem) (connPtr a.input + 2152) (BitVec.ofNat 64 (param a.input 2152)) :=
    c.view.paramField e.geometry a.input (d := 2152) (by decide) (by decide)
  rw [given] at cell
  have ptr : reg s 19 = connPtr a.input := c.conn
  have p27 := c.atPC (off := 108) pc
  let u28 := opf9443669 s
  have r27 := site27 e p27 (by rw [ptr]; exact c.frame.read e _ _ (.inr (.inl cell.insideState)))
  have p28 : At a u28 112 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p27.pc,BitVec.add_assoc]
    rfl
  let u29 := opeb0902bf u28
  have r28 := site28 e p28
  have p29 : At a u29 116 := by
    refine ⟨?_,c.live,c.frame⟩
    change u28.pc + 4 = _
    rw [p28.pc,BitVec.add_assoc]
    rfl
  have r29 := site29 e p29
  have read : reg u28 9 = limit := by
    change s.mem.read64 (reg s 19 + 2152) = _
    rw [ptr,read_word s.mem _ cell.fit,cell.read]
  have bit : ConditionHolds .CC u29.pstate = decide (BitVec.ofNat 64 (ordinal a.input) < limit) := by
    change ConditionHolds .CC (Quic.RxLimits.ARM64.compare (reg s 21) (reg u28 9)) = _
    rw [Quic.RxLimits.ARM64.cmp_cc,ord,read]
  have path := ((r27.append r28).append r29)
  let dest := if BitVec.ofNat 64 (ordinal a.input) < limit then 232 else 120
  let t := {u29 with pc := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.output,c.conn,c.owner⟩,rfl,rfl,status,null,id,ord⟩
  have eq : op540003a3 u29 = t := by
    unfold op540003a3 t dest
    rw [bit,p29.pc]
    simp only [decide_eq_true_eq,BitVec.add_assoc]
    split <;> rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,ptr] at path
  exact path

def limitCheckLog (p : Buffers) {m : Bytes} (r : Resources p m) : List Event :=
  [⟨p.entry + 136, 4, [(.read,connPtr r + 2168,8)]⟩,
   ⟨p.entry + 140, 4, []⟩,
   ⟨p.entry + 144, 4, []⟩]

theorem limitCheck {limit : Address} (given : BitVec.ofNat 64 (param a.input 2168) = limit) (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 136)
    (status : reg s 0 = 0) (null : reg s 10 = 0)
    (id : reg s 20 = BitVec.ofNat 64 a.input.id.val) (ord : reg s 21 = BitVec.ofNat 64 (ordinal a.input)) :
    ∃ t, Runs a (limitCheckLog (buffers a) a.input) s t ∧ Control a (original a) t ∧
      t.mem = s.mem ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 (if limit ≤ BitVec.ofNat 64 (ordinal a.input) then 128 else 148) ∧
      reg t 0 = 0 ∧
      reg t 10 = 0 ∧
      reg t 20 = BitVec.ofNat 64 a.input.id.val ∧
      reg t 21 = BitVec.ofNat 64 (ordinal a.input) := by
  have cell : Field a.b (bytes s.mem) (connPtr a.input + 2168) (BitVec.ofNat 64 (param a.input 2168)) :=
    c.view.paramField e.geometry a.input (d := 2168) (by decide) (by decide)
  rw [given] at cell
  have ptr : reg s 19 = connPtr a.input := c.conn
  have p34 := c.atPC (off := 136) pc
  let u35 := opf9443e6b s
  have r34 := site34 e p34 (by rw [ptr]; exact c.frame.read e _ _ (.inr (.inl cell.insideState)))
  have p35 : At a u35 140 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p34.pc,BitVec.add_assoc]
    rfl
  let u36 := opeb0b02bf u35
  have r35 := site35 e p35
  have p36 : At a u36 144 := by
    refine ⟨?_,c.live,c.frame⟩
    change u35.pc + 4 = _
    rw [p35.pc,BitVec.add_assoc]
    rfl
  have r36 := site36 e p36
  have read : reg u35 11 = limit := by
    change s.mem.read64 (reg s 19 + 2168) = _
    rw [ptr,read_word s.mem _ cell.fit,cell.read]
  have bit : ConditionHolds .CS u36.pstate = decide (limit ≤ BitVec.ofNat 64 (ordinal a.input)) := by
    change ConditionHolds .CS (Quic.RxLimits.ARM64.compare (reg s 21) (reg u35 11)) = _
    rw [Quic.RxLimits.ARM64.cmp_cs,ord,read]
  have path := ((r34.append r35).append r36)
  let dest := if limit ≤ BitVec.ofNat 64 (ordinal a.input) then 128 else 148
  let t := {u36 with pc := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.output,c.conn,c.owner⟩,rfl,rfl,status,null,id,ord⟩
  have eq : op54ffff82 u36 = t := by
    unfold op54ffff82 t dest
    rw [bit,p36.pc]
    simp only [decide_eq_true_eq,BitVec.add_assoc]
    split <;> rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,ptr] at path
  exact path

def openCheckLog (p : Buffers) {m : Bytes} (r : Resources p m) : List Event :=
  [⟨p.entry + 148, 4, [(.read,connPtr r + 2160,8)]⟩,
   ⟨p.entry + 152, 4, []⟩,
   ⟨p.entry + 156, 4, []⟩]

theorem openCheck {limit : Address} (given : BitVec.ofNat 64 (param a.input 2160) = limit) (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 148)
    (status : reg s 0 = 0) (null : reg s 10 = 0)
    (id : reg s 20 = BitVec.ofNat 64 a.input.id.val) (ord : reg s 21 = BitVec.ofNat 64 (ordinal a.input)) :
    ∃ t, Runs a (openCheckLog (buffers a) a.input) s t ∧ Control a (original a) t ∧
      t.mem = s.mem ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 (if BitVec.ofNat 64 (ordinal a.input) < limit then 232 else 160) ∧
      reg t 0 = 0 ∧
      reg t 10 = 0 ∧
      reg t 20 = BitVec.ofNat 64 a.input.id.val ∧
      reg t 21 = BitVec.ofNat 64 (ordinal a.input) ∧
      reg t 22 = limit := by
  have cell : Field a.b (bytes s.mem) (connPtr a.input + 2160) (BitVec.ofNat 64 (param a.input 2160)) :=
    c.view.paramField e.geometry a.input (d := 2160) (by decide) (by decide)
  rw [given] at cell
  have ptr : reg s 19 = connPtr a.input := c.conn
  have p37 := c.atPC (off := 148) pc
  let u38 := opf9443a76 s
  have r37 := site37 e p37 (by rw [ptr]; exact c.frame.read e _ _ (.inr (.inl cell.insideState)))
  have p38 : At a u38 152 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p37.pc,BitVec.add_assoc]
    rfl
  let u39 := opeb1602bf u38
  have r38 := site38 e p38
  have p39 : At a u39 156 := by
    refine ⟨?_,c.live,c.frame⟩
    change u38.pc + 4 = _
    rw [p38.pc,BitVec.add_assoc]
    rfl
  have r39 := site39 e p39
  have read : reg u38 22 = limit := by
    change s.mem.read64 (reg s 19 + 2160) = _
    rw [ptr,read_word s.mem _ cell.fit,cell.read]
  have bit : ConditionHolds .CC u39.pstate = decide (BitVec.ofNat 64 (ordinal a.input) < limit) := by
    change ConditionHolds .CC (Quic.RxLimits.ARM64.compare (reg s 21) (reg u38 22)) = _
    rw [Quic.RxLimits.ARM64.cmp_cc,ord,read]
  have path := ((r37.append r38).append r39)
  let dest := if BitVec.ofNat 64 (ordinal a.input) < limit then 232 else 160
  let t := {u39 with pc := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.output,c.conn,c.owner⟩,rfl,rfl,status,null,id,ord,read⟩
  have eq : op54000263 u39 = t := by
    unfold op54000263 t dest
    rw [bit,p39.pc]
    simp only [decide_eq_true_eq,BitVec.add_assoc]
    split <;> rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,ptr] at path
  exact path


end Quic.PeerStream.ARM64
