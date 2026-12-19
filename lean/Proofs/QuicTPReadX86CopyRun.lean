import Proofs.QuicTPReadX86CopyEntry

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


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}


abbrev readerChildren (a : Invocation os) := decodedChildren a (cidChildren a (copyChildren a))

def copyTrace (p : Profile) (b : Buffers) (cur : Address) : CopyTrace :=
  Quic.Copy.X86_64.traceAt (copyKey p b cur (copyResume b))

theorem CopyArrived.execute (h : CopyArrived a s cur last wire q) (e : Loaded l a)
    (z : CopyGrant a) (seg : Segment a.b (bytes a.initial.mem) cur last v) (sz : v.length = 16)
    (aligned : tokenMask os.profile a.b cur = 0) :
    ∃ t, Route engine os.profile a.b (readerChildren a)
        [.nested .copy (.inr (.inr (copyTrace os.profile a.b cur)))] s t ∧
      t.rip = copyResume a.b ∧ t.ms = none ∧
      t.regs.rsp = s.regs.rsp + 8 ∧ t.regs.rbx = s.regs.rbx ∧ t.regs.r12 = s.regs.r12 ∧
      t.regs.r13 = s.regs.r13 ∧ t.regs.rbp = s.regs.rbp ∧
      Quic.Copy.X86_64.ambient t = Quic.Copy.X86_64.ambient s ∧
      Quic.Copy.Copied s.mem.read t.mem.read (tokenBase os.profile a.b) cur 16 := by
  obtain ⟨input,initial,num,key,ready⟩ := h.certify e z seg sz aligned
  obtain ⟨placed,ret⟩ := copyBinding e
  obtain ⟨t,run,status,mem,abi,frame⟩ :=
    Quic.Copy.X86_64.callerRun (copyOS os) (copyCall a) ⟨copyCall a,input⟩ ready
  have length : (copyTrace os.profile a.b cur).length ≤ 20 := by
    rw [copyTrace,Quic.Copy.X86_64.callerLength];exact Nat.le_refl 20
  have endPC : t.rip = copyResume a.b := abi.1.trans ret
  have witness : copyWitness a s t (copyTrace os.profile a.b cur) := by
    refine ⟨tokenSite os,by cases os <;> rfl,input,initial,num,ready,?_,abi,frame,status,length⟩
    unfold copyTrace
    rw [← key]
    exact run
  have steps := run.2
  change Quic.Copy.X86_64.Executes (copyCall a).actualEntry
    (Quic.Copy.X86_64.expectedTrace (copyCall a).actualEntry input.cpu.regs.rdi input.cpu.regs.rsi
      input.cpu.regs.rdx input.cpu.regs.rsp input.entry.count) input.cpu t at steps
  rw [num,initial,placed,h.dst,h.src,h.arg,h.sp] at steps
  have area := e.geometry.copyArea z.code seg sz aligned
  have area' : Quic.Copy.Registered.EntryGeometry (copyOS os).profile
      (copyKey os.profile a.b cur (copyResume a.b)) := by
    rw [show (copyOS os).profile = os.profile by cases os <;> rfl];exact area
  have execution : copyReturn a s t := by
    refine ⟨_,steps,endPC.trans h.returning.symm,?_⟩
    intro ev inside hit
    have access := Quic.Copy.X86_64.callerTrace (copyOS os) _ area'
      (Quic.Copy.X86_64.registeredAccess ev) (List.mem_map.mpr ⟨ev,by
        simpa only [copyKey,show copyCountOffset os.profile = 80 by cases os <;> rfl] using inside,rfl⟩)
    rw [h.returning] at hit
    apply z.code.outside
    rw [← hit]
    have sizeEq : Quic.Copy.Registered.imageSize os.profile + (if os.profile = .linuxRV then 2 else 0) =
        Quic.Copy.Registered.imageSize (copyOS os).profile := by cases os <;> rfl
    rw [copyText,sizeEq];exact access.1
  have regs := frame.2
  dsimp only at regs mem
  rw [num,initial] at regs
  rw [key,initial] at mem
  refine ⟨t,.call .copy (copyPresent os) (congrArg some h.pc) execution witness
    (fun _ u => copyUnique execution u),endPC,abi.2.1,?_,?_,?_,?_,?_,?_,mem⟩
  all_goals first | rw [regs] <;> rfl | exact frame.1.trans (congrArg Quic.Copy.X86_64.ambient initial)

end Quic.TPRead.X86_64
