import Proofs.QuicPacketBuildTransfer
import Proofs.QuicAppFramesEcho

namespace Quic.PacketBuild.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (submem subvalid subinside wordAt written wordWritten)
open Quic.StreamFrame.Registered (Placed ByteWrite)
open Quic.StreamRead (address)

structure Prefix (p : Profile) (b : Buffers) (m t : Bytes) (slots : List (Nat × Address))
    (xs : List UInt8) : Prop where
  fit : b.start + xs.length ≤ 1184
  written : ∃ v, Placed (numbered b m) v b.cursor xs ∧ Installed p b v t slots

variable {p : Profile} {b : Buffers} {m t u : Bytes} {n i : Nat} {x : Address}
    {slots : List (Nat × Address)} {xs ys : List UInt8} {q : Transfer}

theorem Prefix.start (g : Geometry p b) (bank : Installed p b (numbered b m) t slots) :
    Prefix p b m t slots [] :=
  ⟨Nat.le_trans g.start (by decide),_,Placed.nil _ _,bank⟩

theorem Prefix.add (h : Prefix p b m t slots xs) (g : Geometry p b)
    (put : Placed t u (b.atByte n) ys) (pos : n = xs.length)
    (fit : b.start+n+ys.length ≤ 1184) : Prefix p b m u slots (xs ++ ys) := by
  obtain ⟨v,hv,bank⟩ := h.written
  subst n
  obtain ⟨w,put',after⟩ := bank.placed g fit put
  refine ⟨by rw [List.length_append];omega,w,hv.append put' ?_,after⟩
  have lim := g.atByteBound (n := 0) (i := xs.length + ys.length) (by omega)
  simpa [Buffers.atByte,Nat.add_assoc] using lim

theorem Prefix.byte (h : Prefix p b m t slots xs) (g : Geometry p b)
    {d : UInt8} (put : ByteWrite t u (b.atByte n) d) (pos : n = xs.length)
    (fit : b.start+n < 1184) : Prefix p b m u slots (xs ++ [d]) :=
  h.add g put.single pos fit

theorem Prefix.state (h : Prefix p b m t slots xs) (g : Geometry p b)
    (v : Address) (hit : b.state.Contains v) : t v.toNat = m v.toNat := by
  obtain ⟨z,put,bank⟩ := h.written
  have out : ¬ b.record.Contains v := (List.pairwise_cons.mp g.apart).1 _ (by simp) v hit
  have pn : inside b.record (b.packet+24) 8 := g.packetWord (i := 24) (by decide)
  have miss : ¬ ((b.packet+24).toNat ≤ v.toNat ∧ v.toNat < (b.packet+24).toNat+8) :=
    fun here => out (submem pn here)
  have at0 : b.atByte 0 = b.cursor := by simp [Buffers.atByte]
  rw [← at0] at put
  rw [bank.state g hit,g.outsideWire (by simpa using h.fit) put _ (g.stateWire _ hit)]
  simp only [numbered,Quic.StreamFree.Registered.written,Quic.HeapAlloc.Write.apply,miss,
    if_false,identifiedOutside g m out]

theorem Prefix.read (h : Prefix p b m t slots xs) (g : Geometry p b)
    (hit : inside b.state x 8) : wordAt t x = wordAt m x :=
  sameWord g.state hit (h.state g)

theorem Prefix.copy (h : Prefix p b m t slots xs) (g : Geometry p b)
    (r : Room b q) (put : Placed t u (q.dst b) (q.data t)) (pos : q.pos = xs.length) :
    Prefix p b m u slots (xs ++ q.data m) := by
  have eq : q.data t = q.data m := by
    unfold Transfer.data
    apply List.map_congr_left
    intro j hj
    exact h.state g _ (r.srcHit g (List.mem_range.mp hj))
  rw [eq] at put
  exact h.add g put pos (by rw [q.length];exact r.fit)

theorem Geometry.connectionAligned (g : Geometry p b) (fit : i+8 ≤ 2520)
    (al : i%8 = 0) : (b.connection + BitVec.ofNat 64 i).toNat%8 = 0 := by
  have eq : (b.connection + BitVec.ofNat 64 i).toNat = b.connection.toNat+i :=
    offset_nat (subvalid g.state g.connRange) fit (by decide)
  rw [eq,g.connection_nat,Nat.add_mod,al,Nat.add_mod b.arena.toNat b.connOffset,
    g.aligned _ (by simp),g.connAlign]

def destMove (b : Buffers) (n : Nat) : Transfer :=
  ⟨b.connection+112,n,b.destinationSize⟩

def sourceMove (b : Buffers) : Transfer := ⟨b.connection+96,7+b.destinationSize,8⟩

def retryMove (b : Buffers) (n : Nat) : Transfer :=
  ⟨b.token,n,if b.client then b.tokenSize else 0⟩

theorem Geometry.destRoom (g : Geometry p b) (lim : n ≤ 6) : Room b (destMove b n) := by
  have := g.cid
  refine ⟨by have := g.start;unfold destMove;simp only;omega,?_⟩
  intro nz
  exact subinside g.connRange (inside_offset (subvalid g.state g.connRange) (d := 112)
    (w := b.destinationSize) (by change _ ≤ 2520;omega) (Nat.pos_of_ne_zero nz))

theorem Geometry.sourceRoom (g : Geometry p b) : Room b (sourceMove b) := by
  refine ⟨?_,fun _ => g.connectionRead (i := 96) (by decide)⟩
  have := g.cid
  have := g.start
  change b.start+(7+b.destinationSize)+8 ≤ 1184
  omega

theorem Geometry.retryRoom (g : Geometry p b)
    (lim : b.start+n+(if b.client then b.tokenSize else 0) ≤ 1184) : Room b (retryMove b n) := by
  refine ⟨lim,?_⟩
  simp only [retryMove]
  split
  · intro nz
    exact inside_offset g.state (d := b.tokenOffset) (g.token nz).2 (Nat.pos_of_ne_zero nz)
  · simp

def wordBytes (w : Address) := (List.range 8).map fun i => UInt8.ofBitVec (AddRef.littleEndianByte w i)

theorem wordPlaced (m : Bytes) (x w : Address) (valid : x.toNat+8 ≤ 2^64) :
    Placed m (written m x w) x (wordBytes w) := by
  constructor
  · intro i hi
    simp only [wordBytes,List.getElem_map,List.getElem_range]
    exact Quic.AppFrames.Registered.echoLoad valid (wordWritten _ _ _) i (by simpa [wordBytes] using hi)
  · intro v out
    simp only [wordBytes,List.length_map,List.length_range] at out
    simp only [written,Quic.HeapAlloc.Write.apply]
    split
    · omega
    · rfl

theorem Geometry.sourceBytes (g : Geometry p b) (m : Bytes) :
    (sourceMove b).data m = wordBytes (wordAt m (b.connection+96)) := by
  unfold Transfer.data sourceMove wordBytes
  apply List.map_congr_left
  intro i hi
  exact Quic.AppFrames.Registered.echoLoad (subvalid g.state (g.connectionRead (i := 96) (by decide)))
    rfl i (List.mem_range.mp hi)

end Quic.PacketBuild.Registered
