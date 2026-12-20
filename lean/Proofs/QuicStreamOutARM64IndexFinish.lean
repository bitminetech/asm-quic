import Proofs.QuicStreamOutARM64IndexRun

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.StreamFree.Registered (written)
variable {s t : Arm64.State}

def returnedSlots (a : Invocation os) : List (Nat × Address) :=
  (8,a.b.q.slot.toBitVec.setWidth 64)::indexSlots a

structure AfterIndex (a : Invocation os) (t : Arm64.State) : Prop where
  frame : Framed a t
  pc : t.pc = a.b.entry + 100
  bank : Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (returnedSlots a)
  sp : t.sp = a.b.fp os.profile
  arena : reg t 27 = a.b.arena
  packet : reg t 23 = a.b.packet
  stream : reg t 20 = a.b.stream
  connection : reg t 19 = a.b.connection
  cursor : reg t 21 = a.b.cursor
  limit : reg t 22 = a.b.cursor + BitVec.ofNat 64 a.b.q.room
  report : reg t 28 = a.b.report
  space : reg t 26 = a.b.request+16
  live : t.status = .Running
  vectors : t.vregs = a.initial.vregs
  platform : reg t 18 = reg a.initial 18

theorem afterIndex (e : Loaded l a) (h : LiveIndex a s) (done : IndexResult a s t) :
    AfterIndex a t := by
  have g := e.geometry
  have addr : indexOutput os.profile a.b = cell os.profile a.b 8 := by
    cases os <;> rfl
  have wr := g.indexWrite
  obtain ⟨frame,mem⟩ := store_at e h.frame (t := t) (w := a.b.q.slot.toBitVec.setWidth 64)
    wr done.memory
  have pc : t.pc = a.b.entry + 100 := done.pc
  rw [addr] at mem
  have bank : Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem) (returnedSlots a) :=
    h.bank.push (i := 8) (w := a.b.q.slot.toBitVec.setWidth 64) g
      (by cases os <;> decide) (by decide) (by simp [indexSlots,saved]) mem
  have top : t.sp = a.b.fp os.profile := by
    rw [done.sp,h.sp,childSP,show os.profile.stack = 0 by cases os <;> rfl]
    simp
  have vec := congrArg Arm64.State.vregs done.ambient
  change t.vregs = s.vregs at vec
  exact ⟨frame,pc,bank,top,
    (done.kept 27 (by decide) (by decide) (by decide) (by decide)).trans h.arena,
    (done.kept 23 (by decide) (by decide) (by decide) (by decide)).trans h.packet,
    (done.kept 20 (by decide) (by decide) (by decide) (by decide)).trans h.stream,
    (done.kept 19 (by decide) (by decide) (by decide) (by decide)).trans h.connection,
    (done.kept 21 (by decide) (by decide) (by decide) (by decide)).trans h.cursor,
    (done.kept 22 (by decide) (by decide) (by decide) (by decide)).trans h.limit,
    (done.kept 28 (by decide) (by decide) (by decide) (by decide)).trans h.report,
    (done.kept 26 (by decide) (by decide) (by decide) (by decide)).trans h.space,
    done.live,vec.trans h.vectors,
    (done.kept 18 (by decide) (by decide) (by decide) (by decide)).trans h.platform⟩

def indexedLog (a : Invocation os) (rest : Children Arm64.State) :
    List (Observation (indexChild a rest).Log) :=
  (indexEntryLog os.profile a).map Observation.step ++ [.nested .index (.inl (lookupTrace a.b))]

theorem indexed (e : Loaded l a) (img : IndexImage a) (rest : Children Arm64.State) :
    ∃ t, Route engine os.profile a.b (indexChild a rest) (indexedLog a rest) a.initial t ∧
      AfterIndex a t ∧ StreamIndex.Registered.Footprint os.profile (lookupKey a.b) := by
  obtain ⟨u,head,h⟩ := launchIndex e (indexChild a rest)
  obtain ⟨t,tail,done,safe⟩ := runIndex e img rest h
  exact ⟨t,.append head tail,afterIndex e h done,safe⟩

end Quic.StreamOut.ARM64
