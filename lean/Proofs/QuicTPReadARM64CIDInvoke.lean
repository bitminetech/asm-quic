import Proofs.QuicTPReadARM64CIDInput
import Proofs.QuicTPReadCIDLeases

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

def cidSite (os : OS) (k : Identity) : Site os.profile :=
  ⟨match k with | .original => 3 | .initial => 4 | .retry => 5, by cases os <;> cases k <;> decide⟩

def cidOffset : Identity → Nat
  | .original => 840
  | .initial => 960
  | .retry => 1048

def cidIndex : Identity → Nat
  | .original => 210
  | .initial => 240
  | .retry => 262

theorem afterPass (k : Identity) : passSite k + 20 = cidOffset k := by
  cases k <;> rfl

def cidDistance : Identity → BitVec 64
  | .original => -904
  | .initial => -1024
  | .retry => -1112

theorem cidPresent (os : OS) : used os.profile .cid := by
  unfold used
  cases os <;> decide +kernel

theorem cidTarget (e : Loaded l a) (k : Identity) :
    a.b.entry + BitVec.ofNat 64 (cidOffset k) + cidDistance k =
      a.b.child .cid := by
  have delta : (callSite (cidSite os k)).entry - (linkMap os.profile).entry =
      BitVec.ofNat 64 (cidOffset k) + cidDistance k := by cases os <;> cases k <;> rfl
  have child := e.located.child (cidSite os k)
  rw [show (callSite (cidSite os k)).kind = .cid by cases os <;> cases k <;> rfl] at child
  rw [child,(a.calls (cidSite os k)).entryIdentity,(e.link _).1,(e.link _).2.2,
    e.located.entry,l.entryIdentity,e.incoming.1]
  have slide (x y shift off : Address) (eq : y - x = off) :
      x + shift + off = y + shift := by
    rw [← eq,BitVec.add_assoc,BitVec.add_comm shift,← BitVec.add_assoc,
      BitVec.add_comm x,BitVec.sub_add_cancel]
  rw [BitVec.add_assoc]
  exact slide _ _ _ _ delta

def cidResume (k : Identity) (b : Buffers) := b.entry + BitVec.ofNat 64 (cidOffset k + 4)

theorem cidResumeAddress (e : Loaded l a) (k : Identity) :
    continuation (a.calls (cidSite os k)) = cidResume k a.b := by
  have off : (callSite (cidSite os k)).edge.site + BitVec.ofNat 64 (os.profile : Profile).callLength =
      (linkMap os.profile).entry + BitVec.ofNat 64 (cidOffset k + 4) := by cases os <;> cases k <;> rfl
  have swap (x s d : Address) : x+s+d = x+d+s := by
    rw [BitVec.add_assoc,BitVec.add_comm s,← BitVec.add_assoc]
  rw [continuation,(a.calls (cidSite os k)).callIdentity,(e.link _).2.1,(e.link _).2.2,
    cidResume,e.located.entry,l.entryIdentity,e.incoming.1,swap,off,swap]

set_option linter.unusedSimpArgs false

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [Program.evalInst,execInstWithSvc,execLogicalShift,execLogicalImm,execBitfield,execStp,execCondSelect,execLdp,execLdr,execStr,execMoveWide,
    execAddSubImm,execAddSubShift,execDataProc2,execDataProc3,State.setPState,evalAddSub,AddWithCarry64,evalLogical,shiftVal,shift32,shift64,
    checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,evalAddrMode,extendVal,extendVal,MemWidth.bytes,
    Memory.readSized,Memory.writeSized,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.setMem,State.advancePC,State.setPC,reg,State.readReg32,
    BitVec.sub_eq_add_neg,BitVec.setWidth_add,BitVec.setWidth_setWidth_of_le, *]))

def callCID (k : Identity) (s : Arm64.State) : Arm64.State :=
  {s with regs := s.regs.write 30 (s.pc+4),pc := s.pc+cidDistance k}

theorem cidInstruction (k : Identity) :
    instruction ⟨cidIndex k, by cases k <;> decide⟩ = .bl (cidDistance k) := by
  cases k <;> rfl

theorem cidStep (k : Identity) (e : Loaded l a) (f : Framed a s) (live : s.status = .Running)
    (pc : s.pc = a.b.entry + BitVec.ofNat 64 (cidOffset k)) :
    Path engine os.profile a.b [⟨a.b.entry + BitVec.ofNat 64 (cidOffset k),4,[]⟩] s (callCID k s) := by
  have idx : cidIndex k < words.length := by cases k <;> decide
  have pos : cidOffset k = 4 * (cidIndex k) := by cases k <;> rfl
  have eval : (program a.b.entry).evalInst (instruction ⟨cidIndex k,idx⟩) s = callCID k s := by
    rw [cidInstruction k]
    evaluateScalar callCID
    all_goals try rfl
  rw [pos] at pc
  have path := wrapperAt e.geometry (size os _) ⟨cidIndex k,idx⟩
    (Framed.text e f).wrapper live pc eval (.nil _)
  cases k <;> exact path

end Quic.TPRead.ARM64
