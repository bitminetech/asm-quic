import Proofs.QuicShellNowX86Scalar

namespace Quic.ShellNow.X86_64
open Quic.Baseline
open Quic.Winsock (plus reads)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open Quic.Winsock.X86_64 (CoreKeep ABI)
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .windowsX86} {p : Key} {s t u : Cpu} {es : List Event}

theorem congrStep {v : Cpu} {ev obs : Event}
    (path : Segment (engine p) p t (obs :: es) v)
    (eq : obs = ev) : Segment (engine p) p t (ev :: es) v := eq ▸ path

theorem alignedFrame (g : Geometry .x86 p) :
    (p.frame .x86).toNat % 16 = 0 := by
  rw [g.frame_nat]
  have lo := g.low
  have al : p.sp.toNat % 16 = 8 := g.align
  simp only [frameSize] at * <;> omega

theorem replyFrame {c : Address} {q : Query} (r : Reply q p u c t) : Frame p u.mem t.mem :=
  fun v h => r.outside v (fun h' => h (.inl h'.1))

theorem bufferRoom (q : Query) (g : Geometry .x86 p) :
    inside (p.stack .x86) (buffer q p) 8 := by
  cases q
  · simpa [buffer,plus] using g.room 32 8 (by decide) (by decide)
  · exact g.room 40 8 (by decide) (by decide)

theorem possible (q : Query) (g : Geometry .x86 p) (u : Cpu) (n : Native q p u)
    (value : Address) : ∃ v, Reply q p u value v := by
  have eq : u.regs.rcx = buffer q p := n.2.2.2.2.2.2.1
  have room := bufferRoom q g
  have valid : (Region.mk (buffer q p) 8).Valid := by
    have h := room.2
    have h' := g.stackValid
    unfold Region.Valid at *
    simp only
    omega
  have fr : MemoryFrame (area q p) u.mem (u.mem.writeSize .q u.regs.rcx value) := by
    apply MemoryFrame.word
    intro i hi
    rw [eq]
    exact ⟨offset_in g.stackValid room hi,.inr (offset_in valid
      (show inside ⟨buffer q p,8⟩ (buffer q p) 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi)⟩
  refine ⟨{u with
      regs := {u.regs with rax := 1, rsp := u.regs.rsp+8},
      rip := u.mem.readSize .q u.regs.rsp, ms := none, flags := {u.flags with df := false},
      mem := u.mem.writeSize .q u.regs.rcx value},
    rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,fun _ _ => rfl,
    ?_,Quic.DerIntGet.X86_64.readWordWrite _ _ _,fr⟩
  change (1#64).setWidth 32 ≠ 0
  decide

theorem savedReturn (e : Loaded l p s) (fr : Frame p s.mem t.mem) :
    t.mem.readSize .q p.sp = p.ret := by
  refine (MemoryFrame.read64 fr _ ?_).trans e.ret
  exact fun _ hi => e.geometry.protectedReturn _ (offset_in e.geometry.high
    (show inside (p.saved .x86) p.sp 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hi)

theorem canonicalStub (q : Query) (e : Loaded l p s) : canonical (p.stub q) = true := by
  apply e.canonicalCode
  right
  refine ⟨q,?_⟩
  exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right
    (show 0 < ((image .x86).native q).stub.length by cases q <;> decide)⟩


end Quic.ShellNow.X86_64
