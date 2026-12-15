import Proofs.QuicStreamResetLocalPreserve
import Proofs.QuicStreamResetLocalARM64Return
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalARM64Entry

namespace Quic.StreamResetLocal.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State} {p : Buffers}


theorem exitImage {m : Memory} (entry : Loaded l a)
    (f : MemoryFrame (changed os.profile (buffers a)) a.initial.mem m) :
    HasImage (buffers a).entry m := by
  have out (i : Nat) (hi : i < 84) :
      ¬ changed os.profile (buffers a) ((buffers a).entry + BitVec.ofNat 64 i) := by
    apply entry.geometry.codeKept
    exact address_inside _ entry.geometry.codeValid (by
      change i < ((buffers a).code os.profile).size
      rwa [code_size])
  have img := entry.wrapperImage
  rw [← entry.link.parent] at img
  intro i
  obtain ⟨aligned, executable, fetched⟩ := img i
  refine ⟨aligned, (f.executable _ _).trans executable, ?_⟩
  rw [← fetched, f.read32]
  intro j fit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply out
  have bound : i.val < 21 := i.isLt
  omega

theorem readFrame (e : Loaded l a)
    (mem : MemoryFrame (changed os.profile (buffers a)) a.initial.mem s.mem)
    (off : Nat) (fit : off + 8 ≤ 16) :
    s.mem.canRead ((buffers a).frame + BitVec.ofNat 64 off) 8 = true := by
  apply mem.readable
  apply e.readable
  apply Or.inr; apply Or.inr; apply Or.inr
  exact inside_offset e.geometry.stackValid (by change off + 8 ≤ 16 + os.profile.stack; omega) (by decide)

theorem skipDrop (e : Loaded l a) (ctl : Control a s) (pc : s.pc = (buffers a).entry + 72) :
    MemoryFrame (changed os.profile (buffers a)) a.initial.mem s.mem ∧
    Restored a s ∧ s.pc = (buffers a).entry + 72 := by
  have mem := ctl.memory.weaken (localChange os.profile)
  exact ⟨mem,⟨ctl.sp,ctl.live,ctl.vec,ctl.regs,exitImage e mem,readFrame e mem,ctl.fp,ctl.link⟩,pc⟩

theorem afterDrop (e : Loaded l a) (atD : AtDrop a s)
    {input : D.Input (bytes s.mem) (childArgs a s)} {es : List Event}
    (cert : StreamDrop.ARM64.Completed a.callee (childCall a s input) es t) :
    MemoryFrame (changed os.profile (buffers a)) a.initial.mem t.mem ∧
    Restored a t ∧ t.pc = (buffers a).entry + 72 := by
  let p := buffers a
  let q := p.drop os.profile
  let c := childCall a s input
  have coords : StreamDrop.ARM64.buffers c = q := childCoordinates e atD
  have kept := cert.memory
  rw [coords] at kept
  have same : MemoryFrame (fun v => ¬ D.untouched os.profile q v) s.mem t.mem := kept
  have mem : MemoryFrame (changed os.profile p) a.initial.mem t.mem :=
    (atD.ctl.memory.weaken (localChange os.profile)).trans (same.weaken fun _ bad ok => bad ok.2)
  have g : Geometry os.profile p := e.geometry
  have ret := (e.link.targets e.incoming.1).2
  obtain ⟨pc,sp,live,vec,regs,_⟩ := cert.abi
  have save (d : Nat) (fit : d + 8 ≤ 16) :
      t.mem.read64 (p.frame + BitVec.ofNat 64 d) = s.mem.read64 (p.frame + BitVec.ofNat 64 d) :=
    same.read64 _ fun i hi bad => bad (g.stackKept _ (writable_readable _ (g.stackMem fit i hi)))
  have fp := save 0 (by decide)
  rw [show p.frame + BitVec.ofNat 64 0 = p.frame from BitVec.add_zero _] at fp
  refine ⟨mem,⟨sp.trans atD.ctl.sp,live,vec.trans atD.ctl.vec,
    fun j h u v => (regs j h).trans (atD.ctl.regs j h u v),
    exitImage e mem,readFrame e mem,fp.trans atD.ctl.fp,(save 8 (by decide)).trans atD.ctl.link⟩,?_⟩
  exact pc.trans (ret.trans (by cases os <;> rfl))

end Quic.StreamResetLocal.ARM64
