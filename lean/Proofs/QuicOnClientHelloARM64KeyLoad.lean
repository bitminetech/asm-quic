import Proofs.QuicOnClientHelloARM64KeyLoadSites

namespace Quic.OnClientHello.ARM64.Inner
open Quic.Baseline Quic.OnClientHello.Registered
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

open Quic.TPRead (Wire)
open Quic.OnEE (word_read malformed)
variable {q : Offers} {mark cur last : Address} {xs ys : Wire} {hi lo : UInt8} {n : Nat}

variable {payload : Wire} {tag : Nat}

def loadGroupLog (p : Profile) (b : Buffers) : List Event :=
  [⟨b.entry+1580,4,[(.read,cell p b 32,8)]⟩]

theorem loadGroupScope (e : Loaded l a) : Scoped os.profile a.b (loadGroupLog os.profile a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1580)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,cell os.profile a.b 32,8))
      (show reads os.profile a.b (cell os.profile a.b 32) 8 from
        .inr (.inr (.inl (g.frameRead (d := 32) (by cases os <;> decide) (by decide))))))) ?_
  exact .empty

structure GroupAt (a : Invocation os) (s : Arm64.State) (off : Nat)
    (cur last : Address) (payload xs ys : Wire) (q : Offers) (mark : Address) (tag : Nat) : Prop where
  data : KeyAt a s off cur last payload xs ys q mark
  code : reg s 9 = BitVec.ofNat 64 tag
  small : tag < 65536

theorem loadGroup (e : Loaded l a) (c : Children Arm64.State)
    (h : KeyAt a s 1580 cur last payload xs ys q mark)
    (stored : TagAt a s tag) (small : tag < 65536) :
    ∃ t, Route engine os.profile a.b c ((loadGroupLog os.profile a.b).map Observation.step) s t ∧
      GroupAt a t 1584 cur last payload xs ys q mark tag := by
  have g := h.scan
  have f := g.exit
  have p0 : s.pc = a.b.entry + 1580 := f.pc
  have addr : s.sp+32 = cell os.profile a.b 32 := by rw [f.sp];rfl
  have key : s.mem.read64 (s.sp+32) = BitVec.ofNat 64 tag := by
    rw [addr,read_word _ _ (e.geometry.frameFit (d := 32) (by cases os <;> decide))]
    exact stored
  have r := at_inst1580 e f.frame f.live p0
    (Quic.StreamAdvance.ARM64.spAligned_of_mod s (by rw [f.sp];exact e.geometry.fp_aligned))
    (by rw [addr];exact Framed.read e f.frame _ _ (.inr (.inr (.inl (e.geometry.frameRead (d := 32) (by cases os <;> decide) (by decide))))))
  let t := inst1580 s
  have p1 : t.pc = a.b.entry + 1584 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have path : Path engine os.profile a.b (loadGroupLog os.profile a.b) s t := by
    unfold loadGroupLog
    rw [← addr]
    exact r
  exact ⟨_,.block path (loadGroupScope e),⟨⟨⟨f.frame,f.live,p1,f.sp,f.ambient,f.bank⟩,
    g.outside,g.deferred,g.conn,g.limit,g.work,g.tls,g.base,g.key,g.group,g.flags,g.params⟩,
    h.input,h.start,h.size,h.limit,h.endPtr,h.next,h.bound⟩,key,small⟩

end Quic.OnClientHello.ARM64.Inner
