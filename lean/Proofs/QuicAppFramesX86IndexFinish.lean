import Proofs.QuicAppFramesX86IndexRun
import Proofs.QuicAppFramesX86IndexSetup
namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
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
variable {ring : Load os.profile}

variable {q : Quic.AppFrames.State} {c : Control}

variable {x : Slot} {m : Bytes} {n : Nat} {t : Cpu}

theorem BeforeLookup.back (pre : BeforeLookup a m n x s) (e : Loaded l a) :
    let u := invoke a.b Call.lookup s
    AtLookup a m x u → IndexResult x a u t → Active a t 909 n ∧
      Installed os.profile a.b m (bytes t.mem) ((88,BitVec.ofNat 64 (a.b.streamOffset x.index)) :: dataSlots a) := by
  intro u h done
  have act := pre.active
  have g := e.geometry
  have addr : indexOutput os.profile a.b = cell os.profile a.b 88 := by
    cases os <;> rfl
  have wr := show writes os.profile a.b (indexOutput os.profile a.b) 8 from .inr (.inr (.inr (.inr (indexOut g))))
  obtain ⟨frame,mem⟩ := store_at e h.frame (t := t) (w := BitVec.ofNat 64 (a.b.streamOffset x.index))
    wr done.memory
  have pc : t.rip = a.b.entry + 909 := done.pc
  rw [addr] at mem
  have bank := h.bank.tail.push (i := 88) (w := BitVec.ofNat 64 (a.b.streamOffset x.index)) g
      (by cases os <;> decide) (by decide) (by simp [dataSlots,saved]) mem
  have top : t.regs.rsp = a.b.fp os.profile := by
    rw [done.sp,h.sp,childSP,show os.profile.stack = 8 by cases os <;> rfl]
    simp
    exact BitVec.sub_add_cancel _ _
  have kept := done.kept
  have env := done.ambient
  simp only [StreamAt.X86_64.nonvolatile,Prod.mk.injEq] at kept
  simp only [StreamAt.X86_64.ambient,Prod.mk.injEq] at env
  obtain ⟨bx,bp,cursor,limit,packet,arena⟩ := kept
  obtain ⟨fs,gs,xmm,mxcsr,mmx,df⟩ := env
  refine ⟨⟨frame,pc,top,arena.trans act.arena,packet.trans act.packet,
    bx.trans act.connection,cursor.trans act.cursor,limit.trans act.limit,done.live,df.trans act.direction,?_⟩,bank⟩
  rw [← act.ambient]
  change Quic.HeapFree.X86_64.ambient t = Quic.HeapFree.X86_64.ambient u
  unfold Quic.HeapFree.X86_64.ambient
  rw [df,fs,gs,xmm,mxcsr,mmx]

end Quic.AppFrames.X86_64
