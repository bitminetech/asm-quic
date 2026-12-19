import Proofs.QuicTPReadARM64DecodeWindow
import Proofs.QuicTPReadARM64Empty

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {q : Pending}

theorem savedProtected (a : Invocation os) :
    Protected os.profile (saved a.initial) := by
  intro d hd
  have layout : stageOffset os.profile = 160 := by cases os <;> rfl
  rw [layout]
  simp [saved] at hd
  omega

theorem LoopAt.back {off : Nat} {k : ReadKind} {src stop : Address} {data : Wire}
    (h : LoopAt a s off cur wire q) (e : Loaded l a)
    (b : Back a k s t src stop data) :
    LoopAt a t (callOffset k+4) cur wire q := by
  have mem := h.mem.transfer e.geometry (savedProtected a) b.reply.args.change
  exact ⟨b.frame,b.live,b.pc,b.sp,(b.kept 19 (by decide) (by decide) (by decide)).trans h.conn,
    (b.kept 21 (by decide) (by decide) (by decide)).trans h.cursor,
    (b.kept 22 (by decide) (by decide) (by decide)).trans h.stop,
    (b.kept 23 (by decide) (by decide) (by decide)).trans h.seen,
    ⟨b.ambient.trans h.ambient.1,(b.kept 18 (by decide) (by decide) (by decide)).trans h.ambient.2⟩,mem⟩

set_option linter.unusedSimpArgs false
local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

def tagMove0 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 0 (reg s 21),pc := s.pc+4}

theorem tagMovePath0 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 100) :
    Path engine os.profile a.b [observe a.b.entry 25 s] s (tagMove0 s) := by
  apply wrapperAt e.geometry (size os _) ⟨25,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨25,by decide⟩ = .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 21) .LSL 0 from rfl]
  evaluateScalar tagMove0
  all_goals try rfl

def tagMove1 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 22),pc := s.pc+4}

theorem tagMovePath1 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 104) :
    Path engine os.profile a.b [observe a.b.entry 26 s] s (tagMove1 s) := by
  apply wrapperAt e.geometry (size os _) ⟨26,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨26,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 22) .LSL 0 from rfl]
  evaluateScalar tagMove1
  all_goals try rfl

def tagMoves (b : Buffers) : List Event :=
  [⟨b.entry+100,4,[]⟩,⟨b.entry+104,4,[]⟩]

theorem tagStart (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 100 cur wire q) :
    ∃ t, Route engine os.profile a.b c ((tagMoves a.b).map Observation.step) s t ∧
      LoopAt a t 108 cur wire q ∧ reg t 0 = cur ∧ reg t 1 = a.b.stop := by
  let u := tagMove0 s
  let v := tagMove1 u
  have pc : u.pc = a.b.entry + 104 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have next : v.pc = a.b.entry + 108 := by
    change u.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  have steps := (tagMovePath0 e h.frame h.live h.pc).append
    (tagMovePath1 (s := u) e h.frame h.live pc)
  have path : Path engine os.profile a.b (tagMoves a.b) s v := by
    exact steps
  have scope : Scoped os.profile a.b (tagMoves a.b) :=
    .cons (e.geometry.observed (d := 100) (by rw [size os];decide) (by decide) noAccess)
      (.cons (e.geometry.observed (d := 104) (by rw [size os];decide) (by decide) noAccess) .empty)
  exact ⟨v,.block path scope,⟨h.frame,h.live,next,h.sp,h.conn,h.cursor,h.stop,
    h.seen,h.ambient,h.mem⟩,h.cursor,h.stop⟩

end Quic.TPRead.ARM64
