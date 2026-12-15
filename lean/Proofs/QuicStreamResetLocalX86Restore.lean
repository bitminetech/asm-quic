import Proofs.QuicStreamResetLocalPreserve
import Proofs.QuicStreamResetLocalX86Return
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalX86Entry

namespace Quic.StreamResetLocal.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.HeapFree.X86_64 (ambient preserved)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu} {p : Buffers}


theorem exitImage {m : Mem} (entry : Loaded l a)
    (f : MemoryFrame (changed os.profile (buffers a)) a.initial.mem m) :
    readsImage m.read (buffers a).entry x86Image := by
  have out (i : Nat) (hi : i < 69) :
      ¬ changed os.profile (buffers a) ((buffers a).entry + BitVec.ofNat 64 i) := by
    apply entry.geometry.codeKept
    exact address_inside _ entry.geometry.codeValid (by
      change i < ((buffers a).code os.profile).size
      rwa [code_size])
  have img := entry.wrapperImage
  rw [← entry.link.parent] at img
  exact f.image img out

theorem skipDrop (e : Loaded l a) (ctl : Control a s) (pc : s.rip = addr (buffers a).entry 62) :
    MemoryFrame (changed os.profile (buffers a)) a.initial.mem s.mem ∧
    Restored a s ∧ s.rip = addr (buffers a).entry 62 := by
  have mem := ctl.memory.weaken (localChange os.profile)
  exact ⟨mem,⟨ctl.sp,ctl.live,ctl.regs,ctl.env,exitImage e mem,ctl.ret⟩,pc⟩

theorem afterDrop (e : Loaded l a) (atD : AtDrop a s)
    {input : D.Input (bytes s.mem) (childArgs a s)} {es : List Event}
    (cert : StreamDrop.X86_64.Completed a.callee (childCall a s input) es t) :
    MemoryFrame (changed os.profile (buffers a)) a.initial.mem t.mem ∧
    Restored a t ∧ t.rip = addr (buffers a).entry 62 := by
  let p := buffers a
  let q := p.drop os.profile
  let c := childCall a s input
  have coords : StreamDrop.X86_64.buffers c = q := childCoordinates e atD
  have kept := cert.memory
  rw [coords] at kept
  have same : MemoryFrame (fun v => ¬ D.untouched os.profile q v) s.mem t.mem := kept
  have mem : MemoryFrame (changed os.profile p) a.initial.mem t.mem :=
    (atD.memory.weaken (localChange os.profile)).trans (same.weaken fun _ bad ok => bad ok.2)
  have g : Geometry os.profile p := e.geometry
  have ret := (e.link.targets e.incoming.1).2
  obtain ⟨pc,sp,live,regs,env⟩ := cert.abi
  have stack : t.regs.rsp = p.sp - 8 := by
    change t.regs.rsp = s.regs.rsp + 8 at sp
    rw [sp,atD.sp]
    change p.sp - 16 + 8 = p.sp - 8
    bv_omega
  have returning : t.mem.readSize .q p.sp = p.ret := by
    refine (same.read64 _ ?_).trans atD.ret
    intro i hi bad
    apply bad
    apply g.stackKept
    have bound : 16 + 8 ≤ (p.stackRead os.profile).size := by cases os <;> exact Nat.le_refl 24
    have inside := offset_in g.stackValid (inside_offset g.stackValid bound (by decide : 0 < 8)) hi
    have base : (p.stackRead os.profile).base + BitVec.ofNat 64 16 = p.sp := by
      change p.sp - 16 + 16 = p.sp
      bv_omega
    rw [base] at inside
    exact inside
  refine ⟨mem,⟨stack,live,fun j h => (regs j h).trans (atD.regs j h),
    env.trans atD.env,exitImage e mem,returning⟩,?_⟩
  exact pc.trans (ret.trans (by cases os <;> rfl))

end Quic.StreamResetLocal.X86_64
