import Proofs.QuicTPReadX86DecodeWindow
import Proofs.QuicTPReadX86Empty

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {q : Pending}

theorem savedProtected (q : Pending) (a : Invocation os) :
    Protected os.profile ((0,mask q.seen) :: saved a.initial) := by
  intro d hd
  have layout : stageOffset os.profile = 96 := by cases os <;> rfl
  rw [layout]
  simp [saved] at hd
  omega

theorem LoopAt.back {off : Nat} {k : ReadKind} {src stop : Address} {data : Wire}
    (h : LoopAt a s off cur wire q) (e : Loaded l a)
    (b : Back a k s t src stop data) :
    LoopAt a t (callOffset k+5) cur wire q := by
  have mem := h.mem.transfer e.geometry (savedProtected q a) b.reply.args.change
  have df : t.flags.df = s.flags.df := congrArg Prod.fst b.ambient
  exact ⟨b.frame,b.live,b.pc,b.sp,(b.kept .rbx (by simp)).trans h.conn,
    (b.kept .r12 (by simp)).trans h.cursor,(b.kept .r13 (by simp)).trans h.stop,
    (b.kept .rbp (by simp)).trans h.stage,df.trans h.df,b.ambient.trans h.ambient,mem⟩

set_option linter.unusedSimpArgs false
private theorem allOnes (v : Val) : v &&& 18446744073709551615#64 = v :=
  BitVec.and_allOnes

local macro "evaluateScalar " op:ident : tactic =>
  `(tactic| (unfold $op; simp [step,Cpu.stopped,Cpu.mdHi,Cpu.setMdPair,X86.imulrEncodable,show (Size.q != Size.b) = true by decide,Op.lockIllegal,wellFormed2,Operand.isMem,Operand.isImm,
    Cpu.readOperand,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setFlags,Cpu.undefBit,
    Cpu.readMem,Cpu.writeMem,Cpu.setRip,Cpu.setRipChecked,Cpu.push,Cpu.popValue,Regs.get,Regs.set,
    Ea.addr,Ea.offset,Value.trunc,Value.zext,Value.writeView,Size.mask,Flags.addResult,Flags.shiftCount,
    Flags.subResult,allOnes,BitVec.and_assoc,Scale.toVal,BitVec.and_self, *]))

def tagMove0 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rdi := s.regs.r12},rip := s.rip+3}

theorem tagMovePath0 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 117) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rdi) (.reg .r12),3⟩] s (tagMove0 s) := by
  apply wrapperAt e.geometry (size os _) 117 ⟨.mov .q (.reg .rdi) (.reg .r12),3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar tagMove0
  all_goals try rfl

def tagMove1 (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsi := s.regs.r13},rip := s.rip+3}

theorem tagMovePath1 (e : Loaded l a) (f : Framed a s) (live : s.ms = none)
    (pc : s.rip = a.b.entry + 120) :
    Path engine os.profile a.b [observe s ⟨.mov .q (.reg .rsi) (.reg .r13),3⟩] s (tagMove1 s) := by
  apply wrapperAt e.geometry (size os _) 120 ⟨.mov .q (.reg .rsi) (.reg .r13),3⟩
    (by decide) (Framed.text e f).wrapper pc live (by decide +kernel) _ (.nil _)
  evaluateScalar tagMove1
  all_goals try rfl

def tagMoves (b : Buffers) : List Event :=
  [⟨b.entry+117,3,[]⟩,⟨b.entry+120,3,[]⟩]

theorem tagStart (e : Loaded l a) (c : Children Cpu)
    (h : LoopAt a s 117 cur wire q) :
    ∃ t, Route engine os.profile a.b c ((tagMoves a.b).map Observation.step) s t ∧
      LoopAt a t 123 cur wire q ∧ t.regs.rdi = cur ∧ t.regs.rsi = a.b.stop := by
  let u := tagMove0 s
  let v := tagMove1 u
  have pc : u.rip = a.b.entry + 120 := by
    change s.rip + 3 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have next : v.rip = a.b.entry + 123 := by
    change u.rip + 3 = _
    rw [pc,BitVec.add_assoc];rfl
  have steps := (tagMovePath0 e h.frame h.live h.pc).append
    (tagMovePath1 (s := u) e (h.frame.sameMem rfl) h.live pc)
  have path : Path engine os.profile a.b (tagMoves a.b) s v := by
    simpa [observe,tagMoves,h.pc,pc] using steps
  have scope : Scoped os.profile a.b (tagMoves a.b) :=
    .cons (e.geometry.observed (d := 117) (by rw [size os];decide) (by decide) noAccess)
      (.cons (e.geometry.observed (d := 120) (by rw [size os];decide) (by decide) noAccess) .empty)
  exact ⟨v,.block path scope,⟨h.frame.sameMem rfl,h.live,next,h.sp,h.conn,h.cursor,h.stop,
    h.stage,h.df,h.ambient,h.mem⟩,h.cursor,h.stop⟩

end Quic.TPRead.X86_64
