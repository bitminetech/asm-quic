import Expected.QuicOnClientHelloByteDecoder
import Proofs.QuicOnClientHelloARM64Truncated

namespace Quic.OnClientHello.ARM64.Octet
open Quic.Baseline Quic.OnClientHello.Registered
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

open Arm64

def wordIndex : ByteField → Nat
  | .session => 40
  | .methods => 109
  | .method => 127
  | .versions => 231

def wordOffset (k : ByteField) := 4 * wordIndex k

def callOffset (k : ByteField) := wordOffset k + 32

def decoderSite (os : OS) (k : ByteField) : Site os.profile :=
  ⟨match k with | .session => 1 | .methods => 4 | .method => 5 | .versions => 9, by cases os <;> cases k <;> decide⟩

def distance : ByteField → BitVec 64
  | .session => -13264
  | .methods => -13540
  | .method => -13612
  | .versions => -14028

theorem decoderPresent (os : OS) : used os.profile .rd8 := by
  unfold used
  cases os <;> decide +kernel

theorem branchTarget (e : Loaded l a) (k : ByteField) :
    a.b.entry + BitVec.ofNat 64 (callOffset k) + distance k =
      a.b.child .rd8 := by
  have delta : (callSite (decoderSite os k)).entry - (linkMap os.profile).entry =
      BitVec.ofNat 64 (callOffset k) + distance k := by cases os <;> cases k <;> rfl
  have child := e.located.child (decoderSite os k)
  rw [show (callSite (decoderSite os k)).kind = .rd8 by cases os <;> cases k <;> rfl] at child
  rw [child,(a.calls (decoderSite os k)).entryIdentity,(e.link _).1,(e.link _).2.2,
    e.located.entry,l.entryIdentity,e.incoming.1]
  have slide (x y shift off : Address) (eq : y - x = off) :
      x + shift + off = y + shift := by
    rw [← eq,BitVec.add_assoc,BitVec.add_comm shift,← BitVec.add_assoc,
      BitVec.add_comm x,BitVec.sub_add_cancel]
  rw [BitVec.add_assoc]
  exact slide _ _ _ _ delta

def resume (k : ByteField) (b : Buffers) := b.entry + BitVec.ofNat 64 (callOffset k + 4)

theorem resumeAddress (e : Loaded l a) (k : ByteField) :
    continuation (a.calls (decoderSite os k)) = resume k a.b := by
  have off : (callSite (decoderSite os k)).edge.site + BitVec.ofNat 64 (os.profile : Profile).callLength =
      (linkMap os.profile).entry + BitVec.ofNat 64 (callOffset k + 4) := by cases os <;> cases k <;> rfl
  have swap (x s d : Address) : x+s+d = x+d+s := by
    rw [BitVec.add_assoc,BitVec.add_comm s,← BitVec.add_assoc]
  rw [continuation,(a.calls (decoderSite os k)).callIdentity,(e.link _).2.1,(e.link _).2.2,
    resume,e.located.entry,l.entryIdentity,e.incoming.1,swap,off,swap]

set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

def callDecoder (k : ByteField) (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+distance k}

theorem callInstruction (k : ByteField) :
    instruction ⟨wordIndex k+8, by cases k <;> decide⟩ = .bl (distance k) := by
  cases k <;> rfl

theorem decoderStep (k : ByteField) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (callOffset k)) :
    Path engine os.profile a.b [⟨a.b.entry + BitVec.ofNat 64 (callOffset k),4,[]⟩] s (callDecoder k s) := by
  have idx : wordIndex k + 8 < words.length := by cases k <;> decide
  have pos : callOffset k = 4 * (wordIndex k+8) := by cases k <;> rfl
  have eval : (program a.b.entry).evalInst (instruction ⟨wordIndex k+8,idx⟩) s = callDecoder k s := by
    rw [callInstruction k]
    evaluateScalar callDecoder
    all_goals try rfl
  rw [pos] at pc
  have path := wrapperAt e.geometry (size os _) ⟨wordIndex k+8,idx⟩
    (Framed.text e f).wrapper live pc eval (.nil _)
  cases k <;> exact path

end Quic.OnClientHello.ARM64.Octet
