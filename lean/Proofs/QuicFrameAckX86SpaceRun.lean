import Proofs.QuicFrameAckX86DecoderRun
import Expected.QuicFrameAckX86SpaceCall
import Proofs.QuicFrameAckX86SpaceEntry
import Proofs.QuicSpaceX86

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots temps : Slots} {k : SpaceID} {t : Cpu}
open Quic.Baseline (Equal)

theorem pn_unique {base : Address} {u : Cpu}
    {es fs : List Space.Registered.TraceEvent}
    (left : Space.X86_64.Fetched base s es t)
    (right : Space.X86_64.Fetched base s fs u)
    (len : es.length = fs.length) : t = u ∧ es = fs := by
  induction left generalizing fs u with
  | done => cases right <;> simp_all
  | next _ op _ ih =>
    cases right with
    | done => simp at len
    | next _ other tail =>
      cases Option.some.inj (op.symm.trans other)
      obtain ⟨rfl,rfl⟩ := ih tail (Nat.succ.inj len)
      exact ⟨rfl,rfl⟩

theorem spaceRaw_unique {u : Cpu} (left : spaceRaw a.b s t) (right : spaceRaw a.b s u) : t = u := by
  obtain ⟨_,a,b⟩ := left
  obtain ⟨_,c,d⟩ := right
  exact (pn_unique b d (a.trans c.symm)).1

theorem space_equal (os : OS) : Equal (Space.X86_64.registered (spaceOS os)).Requirements := by
  cases os with
  | linux => exact Space.X86_64.linux_equal
  | windows => exact Space.X86_64.windows_equal
  | macos => exact Space.X86_64.macos_equal


def pnKey (p : Profile) (b : Buffers) (k : SpaceID) : Space.Registered.Public :=
  ⟨b.child .space,spaceIn p b,spaceOut p b,childSP p b,resume b k.call⟩

def pnTrace (p : Profile) (b : Buffers) (k : SpaceID) :=
  Space.Registered.trace p (pnKey p b k)

structure SpaceEvidence (a : Invocation os) (k : SpaceID) (s t : Cpu) : Prop where
  pc : t.rip = resume a.b k.call
  sp : t.regs.rsp = s.regs.rsp + 8
  live : t.ms = none
  keeps : Space.X86_64.nonvolatile t = Space.X86_64.nonvolatile s
  ambient : Space.X86_64.ambient t = Space.X86_64.ambient s
  mem : t.mem = s.mem.writeSize .q (spaceOut os.profile a.b) (k.offset)

theorem AtSpace.run (h : AtSpace a m slots temps k s) (e : Loaded l a) (z : SpaceImage a)
    (rest : Children Cpu) :
    ∃ t, Route engine os.profile a.b (decoderChildren a (spaceChildren a rest))
      [.nested .space (.inr (.inl (pnTrace os.profile a.b k)))] s t ∧ SpaceEvidence a k s t := by
  have value : Space.Registered.result k.value = k.offset := by cases k <;> rfl
  let d := spaceLoad (a.calls (k.call.index os.profile))
  let machine := Space.X86_64.registered (spaceOS os)
  have entry := h.entry e z
  have proof := space_equal os
  obtain ⟨t,run⟩ := proof.terminationAndBounds.1 d s entry
  let es := Space.Registered.trace (spaceOS os).profile (machine.publicKey d s)
  have abi := proof.callingConvention.2 d s es t entry run
  have mem := (proof.referenceOutput d s es t entry run).1
  have fp := proof.memoryBounds d s es t entry run
  have ret : d.actualCall + 5 = resume a.b k.call :=
    (space_link _).trans (resume_eq e k.call).symm
  have dest : d.actualEntry = a.b.child .space := (space_entry _).trans (spaceTarget k e)
  have publicKey : machine.publicKey d s = pnKey os.profile a.b k := by
    change Space.Registered.Public.mk d.actualEntry s.regs.rdi s.regs.rsi s.regs.rsp
      (d.actualCall + 5) = _
    rw [dest,h.sp,ret,h.arg,h.out]
    rfl
  have log : es = pnTrace os.profile a.b k := by
    unfold es pnTrace
    rw [publicKey,show (spaceOS os).profile = os.profile by cases os <;> rfl]
  have raw : spaceRaw a.b s t := by
    refine ⟨es,run.1,?_⟩
    rw [← dest]
    exact run.2
  have evidence : SpaceEvidence a k s t := by
    refine ⟨abi.1.trans ret,abi.2.1,abi.2.2.1,abi.2.2.2.1,abi.2.2.2.2,?_⟩
    change t.mem = s.mem.writeSize .q s.regs.rsi (Space.Registered.result (Space.X86_64.input s)) at mem
    rw [h.out,h.index e,value] at mem
    exact mem
  refine ⟨t,?_,evidence⟩
  rw [← log]
  have site : (callSite (k.call.index os.profile)).kind = .space := by
    cases k <;> cases os <;> rfl
  refine Route.call .space (Call.choose.present os.profile) (congrArg some h.pcEq) raw ?_
    (fun _ right => spaceRaw_unique (a := a) raw right)
  exact ⟨_,site,entry,run,fp⟩

end Quic.FrameAck.X86_64
