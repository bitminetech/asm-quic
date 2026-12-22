import Proofs.QuicPeerIDOkRISCV64Invoke


noncomputable section
namespace Quic.PeerIDOk.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y : Address}

def resumeLog (base : Address) (s : RAMMachine) (m : Nat) :=
  [touch base m false (cursor s 328) 8,quiet base (m+2)]

theorem resume (e : Entry p base s perm) (h : Live p base s z t m off m len)
    (which : m = 76 ∨ m = 172) :
    ∃ u, Path base t (resumeLog base s m) u ∧ Live p base s z u (m+50) off m len := by
  have op : Certified m 2 (.LOAD (328,r 2,r 10,false,8)) := by
    rcases which with rfl|rfl;exact site76;exact site172
  obtain ⟨p1,a⟩ := h.pos.load8 e h.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide))
    328 op (d:=slot s 41) rfl (.inl ⟨rfl,41,by decide,rfl⟩) (slotAligned e (by decide))
  rw [seenStack (base:=base) h.sp m 328 8 false (by rcases which with rfl|rfl <;> exact fun _ => rfl)] at p1
  have f := h.other a (by decide) (by decide)
  have op2 : Certified (m+2) 2 (.JAL (48,r 0)) := by
    rcases which with rfl|rfl;exact site78;exact site174
  obtain ⟨p2,b⟩ := a.go (dest:=m+50) e 48 op2
    (by rcases which with rfl|rfl <;> rw [offset,BitVec.add_assoc] <;> rfl) (by omega)
  have seen : ∀ u, observe (offset base (m+2)) (m+2) u = quiet base (m+2) := by
    rcases which with rfl|rfl <;> exact fun _ => rfl
  rw [seen] at p2
  exact ⟨_,p1.trans p2,f.jump b⟩

structure Copied (p : Placement) (base : Address) (s t : RAMMachine) (pc off : Nat) : Prop where
  fixed : Fixed p base s t pc
  hdr : Header p s t off
  bytes : collect (view p t).byteAt (cursor s off) (size p s) =
    collect (view p s).byteAt (host s) (size p s)

def callLog (p : Placement) (base : Address) (s : RAMMachine) (pc off m : Nat) :=
  invokeLog base s pc ++ (coreLog base s off (size p s) ++ resumeLog base s m)

theorem copied (e : Entry p base s perm) (h : Gate p base s z t pc off m) (hdr : Header p s z off)
    (which : pc = 70 ∧ m = 76 ∨ pc = 166 ∧ m = 172) (start : off = 136 ∨ off = 272)
    (extent : off + size p s ≤ 320) :
    ∃ u, Path base t (callLog p base s pc off m) u ∧ Copied p base s u (m+50) off := by
  obtain ⟨v,q,a⟩ := invoke e h which
  obtain ⟨w,l,b⟩ := core e a (maskClear e start) extent e.hostBound (by omega)
  obtain ⟨u,j,f⟩ := resume e b (by omega)
  exact ⟨u,q.trans (l.trans j),⟨f.pos,f.sp,f.bp,f.rem,f.init,f.keep.slots⟩,f.keep.header hdr,
    f.keep.hostBytes e f.pos.frame e.hostBound⟩

end Quic.PeerIDOk.RISCV64
