import Proofs.QuicRandomARM64Copy
namespace Quic.Random.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}


open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)
open Quic.MessageHash.ARM64 (writable)
variable {z v : State} {m l : Memory} {off n k i j : Nat} {x : Address}


def resumeLog (base : Address) (s : State) : List Event :=
  [⟨base+168,4,[(.read,buf s+200,8)]⟩,⟨base+172,4,[]⟩]

theorem alignedPath (e : Entry base delta s) (span : Span s off n) (h : CopyStart base s z t off n) :
    ∃ u v, Transfer base (some (copyLog base s off n)) t u ∧
      Path base delta u (resumeLog base s) v ∧ Sent base s z v off n := by
  obtain ⟨u,run,live,pc,frame,moved⟩ := copyPath e span h
  have emitted := moved.emitted e span h.source.data h.source.hash
  have code := emitted.stable.code e
  have sp : u.sp = buf s := (congrArg State.sp frame.2).trans h.sp
  have grant : u.mem.canRead (u.sp+200) 8 = true := by
    rw [sp,slotEnd]
    exact emitted.stable.keep.readable _ _ (e.readStack _ (by decide))
  have last : u.mem.read64 (u.sp+200) = offset (cursor s off) (min 32 n) := by
    rw [sp]
    refine Eq.trans ?_ h.last
    apply read64_agrees
    intro j hj
    apply moved.frame
    apply (stackSep e _).2
    have k := scratchNat e (i:=200) (by decide) hj
    have lo := e.room
    change (buf s+200+BitVec.ofNat 64 j).toNat = _ at k
    unfold free;omega
  have p := one (s:=u) (k:=42) code (by decide) pc live (dec42 e) (op42_eq _ _ (bufAlign e sp) grant)
  simp only [observe,sp] at p
  have pc' : (op42 u).pc = base+172 := by change u.pc+4 = _;rw [pc,BitVec.add_assoc];rfl
  have q := one (s:=op42 u) (k:=43) code (by decide) pc' live (dec43 e) (op43_eq _ _)
  refine ⟨_,_,run,p.trans q,?_,live,sp,?_,?_,last,emitted⟩
  · change (op42 u).pc+52 = _
    rw [pc',BitVec.add_assoc];rfl
  · have eq := frame.1 27 (by decide) (by decide) (by decide) (by decide)
    exact (congrArg (· + 224) eq).trans h.keyEq
  · exact (frame.1 21 (by decide) (by decide) (by decide) (by decide)).trans h.count

#print axioms alignedPath
end Quic.Random.ARM64
