import Proofs.QuicTPReadARM64AcceptedTag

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

variable {q : Pending} {next id : Address}

set_option linter.unusedSimpArgs false
local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

def sizeMove0 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 24 (reg s 1),pc := s.pc+4}

theorem sizeMovePath0 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 216) :
    Path engine os.profile a.b [observe a.b.entry 54 s] s (sizeMove0 s) := by
  apply wrapperAt e.geometry (size os _) ⟨54,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨54,by decide⟩ = .logicalShift .W64 .ORR (.gpr 24) .xzr (.gpr 1) .LSL 0 from rfl]
  evaluateScalar sizeMove0
  all_goals try rfl

def sizeMove1 (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 1 (reg s 22),pc := s.pc+4}

theorem sizeMovePath1 (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 220) :
    Path engine os.profile a.b [observe a.b.entry 55 s] s (sizeMove1 s) := by
  apply wrapperAt e.geometry (size os _) ⟨55,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨55,by decide⟩ = .logicalShift .W64 .ORR (.gpr 1) .xzr (.gpr 22) .LSL 0 from rfl]
  evaluateScalar sizeMove1
  all_goals try rfl

def sizeSkip (s : Arm64.State) : Arm64.State := {s with pc := s.pc + 4}

theorem sizeSkipPath (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + 212) (nz : reg s 0 ≠ 0) :
    Path engine os.profile a.b [observe a.b.entry 53 s] s (sizeSkip s) := by
  apply wrapperAt e.geometry (size os _) ⟨53,by decide⟩ (Framed.text e f).wrapper live pc _ (.nil _)
  rw [show instruction ⟨53,by decide⟩ = .cbz .W64 false (.gpr 0) 992 from rfl]
  change s.regs.read 0#5 ≠ 0#64 at nz
  evaluateScalar sizeSkip
  all_goals try rfl

def sizeMoves (b : Buffers) : List Event :=
  [⟨b.entry+212,4,[]⟩,⟨b.entry+216,4,[]⟩,⟨b.entry+220,4,[]⟩]

theorem sizeStart (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 212 cur wire q) (src : reg s 0 = next) (tag : reg s 1 = id)
    (nz : next ≠ 0) :
    ∃ t, Route engine os.profile a.b c ((sizeMoves a.b).map Observation.step) s t ∧
      LoopAt a t 224 cur wire q ∧ reg t 0 = next ∧ reg t 1 = a.b.stop ∧
      reg t 24 = id ∧ t.mem = s.mem := by
  let u := sizeSkip s
  let v := sizeMove0 u
  let w := sizeMove1 v
  have pc : u.pc = a.b.entry + 216 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pc' : v.pc = a.b.entry + 220 := by
    change u.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  have finish : w.pc = a.b.entry + 224 := by
    change v.pc + 4 = _
    rw [pc',BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (sizeMoves a.b) s w :=
    (sizeSkipPath e h.frame h.live h.pc (by rw [src];exact nz)).append
    ((sizeMovePath0 (s := u) e h.frame h.live pc).append (sizeMovePath1 (s := v) e h.frame h.live pc'))
  have scope : Scoped os.profile a.b (sizeMoves a.b) :=
    .cons (e.geometry.observed (d := 212) (by rw [size os];decide) (by decide) noAccess)
      (.cons (e.geometry.observed (d := 216) (by rw [size os];decide) (by decide) noAccess)
      (.cons (e.geometry.observed (d := 220) (by rw [size os];decide) (by decide) noAccess) .empty))
  exact ⟨w,.block path scope,⟨h.frame,h.live,finish,h.sp,h.conn,h.cursor,h.stop,
    h.seen,h.ambient,h.mem⟩,src,h.stop,tag,rfl⟩

end Quic.TPRead.ARM64
