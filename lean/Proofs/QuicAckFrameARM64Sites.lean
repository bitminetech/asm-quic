import Proofs.QuicAckFrameDeposit
import Proofs.QuicAckFrameARM64Push
import Proofs.QuicAckFrameARM64Return

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {v : Varint}


open Quic.Put24.Contract (Profile)
def putBegin (k : Fin 6) : Nat := [100, 220, 296, 376, 472, 548][k.val]!

def displacement (k : Fin 6) : BitVec 64 :=
  ([-64576, -64696, -64772, -64852, -64948, -65024] : List (BitVec 64))[k.val]!

theorem toPut (e : Loaded l a) (k : Fin 6) :
    a.b.entry + BitVec.ofNat 64 (putBegin k + 28) + displacement k = a.b.child .put := by
  have all : ∀ k : Fin 6, (callSite os.profile k).entry - (linkMap os.profile).entry =
      BitVec.ofNat 64 (putBegin k + 28) + displacement k := by
    cases os <;> decide +kernel
  rw [← e.bound.child k,(a.calls k).entryIdentity,(e.link k).1,(e.link k).2.2,
    e.located.entry,l.entryIdentity,e.incoming.1]
  have slide (x y shift off : Address) (eq : y - x = off) :
      x + shift + off = y + shift := by
    rw [← eq,BitVec.add_assoc,BitVec.add_comm shift,← BitVec.add_assoc,
      BitVec.add_comm x,BitVec.sub_add_cancel]
  rw [BitVec.add_assoc]
  exact slide _ _ _ _ (all k)

theorem fromPut (e : Loaded l a) (k : Fin 6) :
    continuation (a.calls k) = a.b.entry + BitVec.ofNat 64 (putBegin k + 32) := by
  have all : ∀ k : Fin 6, putOffset os.profile k + (os.profile).callLength =
      putBegin k + 32 := by cases os <;> decide +kernel
  rw [continuation,e.bound.call k,BitVec.add_assoc,← BitVec.ofNat_add,all]

theorem putAt0 (e : Loaded l a) (h : At a s (putBegin k + 0))
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp) 8 = true) :
    Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 0),4,(observe (buffers a).entry 25 s).data⟩] s (opf90003e1 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site25 e h h0 h1
  · exact site55 e h h0 h1
  · exact site74 e h h0 h1
  · exact site94 e h h0 h1
  · exact site118 e h h0 h1
  · exact site137 e h h0 h1

theorem putAt4 (e : Loaded l a) (h : At a s (putBegin k + 4)) :
    Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 4),4,(observe (buffers a).entry 26 s).data⟩] s (opd2800102 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site26 e h
  · exact site56 e h
  · exact site75 e h
  · exact site95 e h
  · exact site119 e h
  · exact site138 e h

theorem putAt8 (e : Loaded l a) (h : At a s (putBegin k + 8))
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+8) 8 = true) :
    Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 8),4,(observe (buffers a).entry 27 s).data⟩] s (opf90007e2 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site27 e h h0 h1
  · exact site57 e h h0 h1
  · exact site76 e h h0 h1
  · exact site96 e h h0 h1
  · exact site120 e h h0 h1
  · exact site139 e h h0 h1

theorem putAt12 (e : Loaded l a) (h : At a s (putBegin k + 12))
    (h0 : s.spAligned = true)
    (h1 : s.mem.canWrite (s.sp+32) 8 = true) :
    Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 12),4,(observe (buffers a).entry 28 s).data⟩] s (opf90013e0 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site28 e h h0 h1
  · exact site58 e h h0 h1
  · exact site77 e h h0 h1
  · exact site97 e h h0 h1
  · exact site121 e h h0 h1
  · exact site140 e h h0 h1

theorem putAt16 (e : Loaded l a) (h : At a s (putBegin k + 16)) :
    Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 16),4,(observe (buffers a).entry 29 s).data⟩] s (op910003e0 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site29 e h
  · exact site59 e h
  · exact site78 e h
  · exact site98 e h
  · exact site122 e h
  · exact site141 e h

theorem putAt20 (e : Loaded l a) (h : At a s (putBegin k + 20)) :
    Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 20),4,(observe (buffers a).entry 30 s).data⟩] s (op910023e1 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site30 e h
  · exact site60 e h
  · exact site79 e h
  · exact site99 e h
  · exact site123 e h
  · exact site142 e h

theorem putAt24 (e : Loaded l a) (h : At a s (putBegin k + 24)) :
    Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 24),4,(observe (buffers a).entry 31 s).data⟩] s (op910043e2 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site31 e h
  · exact site61 e h
  · exact site80 e h
  · exact site100 e h
  · exact site124 e h
  · exact site143 e h

def callWriter (k : Fin 6) (s : State) : State :=
  {s with regs := s.regs.write 30 (s.pc+4), pc := s.pc+(displacement k)}

theorem putAt28 (e : Loaded l a) (h : At a s (putBegin k + 28)) :
    Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 28),4,(observe (buffers a).entry 32 s).data⟩] s (callWriter k s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site32 e h
  · exact site62 e h
  · exact site81 e h
  · exact site101 e h
  · exact site125 e h
  · exact site144 e h

theorem putAt32 (e : Loaded l a) (h : At a s (putBegin k + 32)) :
    Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 32),4,(observe (buffers a).entry 33 s).data⟩] s (opb4000040 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site33 e h
  · exact site63 e h
  · exact site82 e h
  · exact site102 e h
  · exact site126 e h
  · exact site145 e h

theorem putAt40 (e : Loaded l a) (h : At a s (putBegin k + 40))
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+32) 8 = true) :
    Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 40),4,(observe (buffers a).entry 35 s).data⟩] s (opf94013e0 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site35 e h h0 h1
  · exact site65 e h h0 h1
  · exact site84 e h h0 h1
  · exact site104 e h h0 h1
  · exact site128 e h h0 h1
  · exact site147 e h h0 h1

theorem putAt44 (e : Loaded l a) (h : At a s (putBegin k + 44)) :
    Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 44),4,(observe (buffers a).entry 36 s).data⟩] s (op910063e1 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site36 e h
  · exact site66 e h
  · exact site85 e h
  · exact site105 e h
  · exact site129 e h
  · exact site148 e h

theorem putAt48 (e : Loaded l a) (h : At a s (putBegin k + 48))
    (h0 : s.spAligned = true)
    (h1 : s.mem.canRead (s.sp+16) 8 = true) :
    Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 48),4,(observe (buffers a).entry 37 s).data⟩] s (opf9400be2 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site37 e h h0 h1
  · exact site67 e h h0 h1
  · exact site86 e h h0 h1
  · exact site106 e h h0 h1
  · exact site130 e h h0 h1
  · exact site149 e h h0 h1

theorem putAt52 (e : Loaded l a) (h : At a s (putBegin k + 52)) :
    Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 52),4,(observe (buffers a).entry 38 s).data⟩] s (op8b020003 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site38 e h
  · exact site68 e h
  · exact site87 e h
  · exact site107 e h
  · exact site131 e h
  · exact site150 e h

theorem putAt56 (e : Loaded l a) (h : At a s (putBegin k + 56))
    (h0 : s.mem.canRead (reg s 1) 1 = true) :
    Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 56),4,(observe (buffers a).entry 39 s).data⟩] s (op38401424 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site39 e h h0
  · exact site69 e h h0
  · exact site88 e h h0
  · exact site108 e h h0
  · exact site132 e h h0
  · exact site151 e h h0

theorem putAt60 (e : Loaded l a) (h : At a s (putBegin k + 60))
    (h0 : s.mem.canWrite (reg s 0) 1 = true) :
    Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 60),4,(observe (buffers a).entry 40 s).data⟩] s (op38001404 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site40 e h h0
  · exact site70 e h h0
  · exact site89 e h h0
  · exact site109 e h h0
  · exact site133 e h h0
  · exact site152 e h h0

theorem putAt64 (e : Loaded l a) (h : At a s (putBegin k + 64)) :
    Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 64),4,(observe (buffers a).entry 41 s).data⟩] s (opeb03001f s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site41 e h
  · exact site71 e h
  · exact site90 e h
  · exact site110 e h
  · exact site134 e h
  · exact site153 e h

theorem putAt68 (e : Loaded l a) (h : At a s (putBegin k + 68)) :
    Runs a [⟨(buffers a).entry + BitVec.ofNat 64 (putBegin k + 68),4,(observe (buffers a).entry 42 s).data⟩] s (op54ffffa1 s) := by
  rcases fin6 k with rfl|rfl|rfl|rfl|rfl|rfl
  · exact site42 e h
  · exact site72 e h
  · exact site91 e h
  · exact site111 e h
  · exact site135 e h
  · exact site154 e h

end Quic.AckFrame.ARM64
