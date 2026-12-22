import Proofs.QuicMaybeKeyUpdateARM64Rotate
import Proofs.QuicMaybeKeyUpdateARM64TimerRun

namespace Quic.MaybeKeyUpdate.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (Outside Framed Covers writable)
open Quic.ExpandLabel.ARM64 (OS)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.NextRxKeys.ARM64 (wordRead)

set_option maxRecDepth 25000
set_option maxHeartbeats 2200000
variable {base delta a p : Address} {s t u v x y : State} {os : OS} {k : Nat}

open Quic.PhaseStart.ARM64 (stackBase)
open Quic.PTOPeriodUncapped.ARM64 (ptr)

structure Called (base : Address) (s u v : State) : Prop where
  live : v.status = .Running
  pc : v.pc = timerPC base
  sp : v.sp = stack s
  conn : ptr v 0 = reg s 19
  now : ptr v 1 = reg s 27+208
  link : ptr v 30 = base+144
  mem : v.mem = u.mem

def timerLog (base : Address) : List Event :=
  [⟨base+132,4,[]⟩,⟨base+136,4,[]⟩,⟨base+140,4,[]⟩]

theorem startTimer (e : Entry base s) (h : Changed base s t u) :
    ∃ v, Path base u (timerLog base) v ∧ Called base s u v := by
  have code : HasImage base u.mem := keptImage e (fun a f w _ => h.cells a f w)
  have p := one (s:=u) (k:=33) code (by decide) h.pc h.live dec33 (op33_eq _ _)
  let a := op33 u
  have ip : a.pc = base+136 := by change u.pc+4 = _;rw [h.pc,BitVec.add_assoc];rfl
  have q := one (s:=a) (k:=34) code (by decide) ip h.live dec34 (op34_eq _ _)
  let b := op34 a
  have pc : b.pc = base+140 := by change a.pc+4 = _;rw [ip,BitVec.add_assoc];rfl
  have z := one (s:=b) (k:=35) code (by decide) pc h.live dec35 (op35_eq _ _)
  refine ⟨op35 b,p.trans (q.trans z),⟨h.live,?_,h.sp,h.owner,congrArg (fun a : Address => a+208) h.st,?_,rfl⟩⟩
  · change b.pc+36 = _
    rw [pc,BitVec.add_assoc];rfl
  · change b.pc+4 = _
    rw [pc,BitVec.add_assoc];rfl

theorem Called.loc (c : Called base s u v) (e : Entry base s) :
    (stackBase v).toNat = s.sp.toNat-144 := by
  have h := e.room
  rw [stackBase,c.sp,stack,BitVec.sub_sub]
  exact Quic.ExpandLabel.ARM64.minusNat _ 144 (by omega)

theorem Called.cover (c : Called base s u v) (e : Entry base s) :
    Covers (bottom s) 1920 (stackBase v) 48 := by
  intro a ha
  have := e.room
  unfold within at *
  rw [bottomNat e]
  rw [c.loc e] at ha
  omega

theorem Called.valid (c : Called base s u v) (e : Entry base s) :
    (stackBase v).toNat+48 ≤ 2^64 := by
  rw [c.loc e]
  have := e.room
  have := s.sp.isLt
  omega

theorem Called.entry (c : Called base s u v) (e : Entry base s) (gr : Grants os base s)
    (h : Changed base s t u) : Quic.PhaseStart.ARM64.Entry (timerPC base) v := by
  have g := gr.timer v c.sp c.conn c.now (by rw [c.mem];exact h.keep) (by rw [c.mem];exact h.cells)
  have low := e.room
  have layout := e.layout
  refine ⟨g.image,g.ptoImage,c.pc,c.live,?_,?_,?_,?_,?_,?_,?_,?_,g.codeStack,g.ptoStack,g.codeConn,
    g.ptoConn,g.readClock,g.readVariance,g.readSmooth,g.readDelay,g.readCount,g.readNext,g.writeFirst,
    g.writeClose,g.readStack,g.writeStack⟩
  · rw [c.sp]
    have al := congrArg BitVec.toNat e.innerAligned
    rw [BitVec.toNat_and] at al
    change (stack s).toNat &&& (2^4-1) = 0 at al
    rw [Nat.and_two_pow_sub_one_eq_mod] at al
    exact al
  · rw [c.sp,stackNat e];omega
  · rw [c.link]
    exact (e.code ⟨36,by decide +kernel⟩).1
  · rw [c.conn];exact ⟨layout.connAlign,layout.connection.bound⟩
  · rw [c.now]
    refine ⟨?_,layout.clockSpan.bound⟩
    rw [layout.locClock]
    have := layout.stateAlign
    omega
  · rw [c.conn,c.now]
    intro i hi j hj eq
    have w := inside layout.connection.bound hi
    rw [show atByte (reg s 19) i = atByte (reg s 27+208) j from eq] at w
    exact layout.separate _ w (layout.clockInside (inside layout.clockSpan.bound hj))
  · rw [c.conn]
    intro i hi j hj eq
    have w := inside layout.connection.bound hi
    rw [show atByte (reg s 19) i = atByte (stackBase v) j from eq] at w
    exact layout.connection.apart _ w (c.cover e _ (inside (c.valid e) hj))
  · rw [c.now]
    intro i hi j hj eq
    have w := inside layout.clockSpan.bound hi
    rw [show atByte (reg s 27+208) i = atByte (stackBase v) j from eq] at w
    exact layout.clockSpan.apart _ w (c.cover e _ (inside (c.valid e) hj))

end Quic.MaybeKeyUpdate.ARM64
