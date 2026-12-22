import Proofs.QuicRandomARM64Moved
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


open Quic.Copy.ARM64 (chunkMemory chunkWidth chunkBytes getSrc getDst)

theorem chunkCells (t : State) (eight : Bool)
    (diff : ∀ j < chunkWidth eight, p ≠ offset (getDst t) j) :
    (chunkMemory t eight).cells p = t.mem.cells p := by
  cases eight with
  | true => exact write64_outside _ _ _ _ diff
  | false =>
    have sep : p ≠ getDst t := by simpa [offset] using diff 0 (by decide)
    simp [chunkMemory,Memory.write8,sep]

theorem Moved.extend (span : Span s off n) (h : Moved s off k m t.mem)
    (src : reg t 1 = offset (digestPtr s) k) (dest : reg t 0 = offset (cursor s off) k)
    (eight : Bool) (fit : k + chunkWidth eight ≤ min 32 n) :
    Moved s off (k+chunkWidth eight) m (chunkMemory t eight) := by
  change getSrc t = _ at src
  change getDst t = _ at dest
  refine ⟨Quic.Copy.extend span.fit span.src (.inr span.apart) h.copied fit ?_ ?_,?_,?_⟩
  · intro j hj
    have eq := (chunkBytes t eight).1 _ hj
    change (chunkMemory t eight).read8 (offset (getDst t) j) = t.mem.read8 (offset (getSrc t) j) at eq
    rw [src,dest,plus,plus] at eq
    exact eq
  · intro p apart
    apply (chunkBytes t eight).2
    intro j hj
    change p ≠ offset (getDst t) j
    rw [dest,plus]
    exact apart j hj
  · cases eight
    · exact store8 h.rights
    · exact store64 h.rights
  · intro p hp
    refine (chunkCells t eight ?_).trans (h.frame _ hp)
    intro j hj eq
    rw [dest,plus] at eq
    exact span.dest (i:=k+j) (by omega) (eq ▸ hp)

structure Sent (base : Address) (s z t : State) (off n : Nat) : Prop where
  pc : t.pc = base+224
  live : t.status = .Running
  sp : t.sp = buf s
  keyEq : key t = key s
  count : reg t 21 = BitVec.ofNat 64 (n-min 32 n)
  dest : reg t 0 = offset (cursor s off) (min 32 n)
  data : Emitted s z off n t.mem

def tailLog (base : Address) : List Event := [⟨base+224,4,[]⟩,⟨base+228,4,[]⟩]

theorem tailPath (e : Entry base delta s) (span : Span s off n) (h : Sent base s z t off n) :
    ∃ u, Path base delta t (tailLog base) u ∧ Head base s (off+min 32 n) (n-min 32 n) u ∧
      Emitted s z off n u.mem := by
  have code := h.data.stable.code e
  have p := one (s:=t) (k:=56) code (by decide) h.pc h.live (dec56 e) (op56_eq _ _)
  have pc : (op56 t).pc = base+228 := by change t.pc+4 = _;rw [h.pc,BitVec.add_assoc];rfl
  have q := one (s:=op56 t) (k:=57) code (by decide) pc h.live (dec57 e) (op57_eq _ _)
  have back : (op56 t).pc + (-188) = base+40 := by rw [pc,BitVec.add_assoc];rfl
  exact ⟨_,p.trans q,⟨back,h.live,h.sp,h.keyEq,h.dest.trans (plus _ _ _),h.count,
    by have := span.extent;omega,h.data.stable⟩,h.data⟩

end Quic.Random.ARM64
