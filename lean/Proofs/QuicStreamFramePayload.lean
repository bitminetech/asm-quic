import Proofs.QuicStreamFrameSetup
import Proofs.QuicStreamReadReference

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid wordAt)
open Quic.StreamRead (Chunk Slice Reaches headerFits chunkFits slices metadata address)

def SameHeaders (k : StreamRead.Public) (x y : Nat → Chunk) :=
  ∀ link, headerFits k.values.arenaExtent link → x link = y link

variable {k : StreamRead.Public} {x y : Nat → Chunk} {p : Profile}
    {b : Buffers} {m t : Bytes} {fit : representable b.q}
    {slots : List (Nat × Address)}

theorem SameHeaders.reaches (h : SameHeaders k x y) {link remaining : Nat}
    (walk : Reaches k x link remaining) : Reaches k y link remaining := by
  induction walk with
  | head => exact .head
  | @next link remaining prev hdr valid ih =>
    rw [h link hdr] at valid ⊢
    exact .next ih hdr valid

theorem SameHeaders.partition (h : SameHeaders k x y) (link remaining : Nat) :
    slices k.values.arenaExtent x link remaining = slices k.values.arenaExtent y link remaining := by
  induction remaining using Nat.strongRecOn generalizing link with
  | ind budget ih =>
    conv => lhs;rw [slices]
    conv => rhs;rw [slices]
    by_cases empty : link = 0
    · simp [empty]
    by_cases hdr : headerFits k.values.arenaExtent link
    · simp only [empty,if_false,if_pos hdr,h link hdr]
      by_cases ok : chunkFits k.values.arenaExtent link budget (y link)
      · have smaller : budget - (y link).length < budget := by
          have := ok.1
          have := ok.2.1
          omega
        rw [dif_pos ok,dif_pos ok,ih _ smaller]
      · simp [ok]
    · simp [empty,hdr]

theorem SameHeaders.result (h : SameHeaders k x y) {u v : Nat → UInt8}
    (bytes : ∀ i < k.values.arenaExtent, u i = v i) :
    StreamRead.reference k.values k.queue x u = StreamRead.reference k.values k.queue y v := by
  unfold StreamRead.reference
  rw [h.partition]
  cases eq : slices k.values.arenaExtent y k.queue.head (k.queue.written - k.queue.base) with
  | none => rfl
  | some parts =>
    have sound := (StreamRead.slices_sound _ _ _ _ _ eq).2
    have same : StreamRead.contents parts u = StreamRead.contents parts v := by
      unfold StreamRead.contents
      rw [List.flatMap_def,List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro part mem
      apply List.map_congr_left
      intro i hi
      apply bytes
      have := (sound part mem).2
      have := List.mem_range.mp hi
      omega
    unfold StreamRead.contents at same
    dsimp only
    rw [same]

theorem SameHeaders.transfer {source target : Word} {pub auth : Nat → Prop}
    (h : SameHeaders k (metadata target k.arena) (metadata source k.arena))
    (loan : StreamRead.Provenance k source pub auth) :
    StreamRead.Provenance k target (fun i => pub i ∧ headerFits k.values.arenaExtent i) auth := by
  constructor
  · intro dest count queue link rem visit fits
    exact ⟨loan.metadataPublic dest count queue _ _ (h.reaches visit) fits,fits⟩
  · intro dest count queue link rem visit fits ok
    rw [h link fits] at ok ⊢
    exact loan.payloadAuthorized dest count queue _ _ (h.reaches visit) fits ok

theorem Installed.inArena (bank : Installed p b m t slots) (g : Geometry p b)
    {prior live : Word} (source : ∀ v : Address, v.toNat+8 ≤ 2^64 → prior v = wordView m v)
    (current : ∀ v : Address, v.toNat+8 ≤ 2^64 → live v = wordView t v)
    {i : Nat} (ok : i+8 ≤ b.q.arena) :
    live (address b.arena i) = prior (address b.arena i) := by
  have hit : inside b.state (address b.arena i) 8 := inside_offset g.state ok (by decide)
  have valid : (address b.arena i).toNat + 8 ≤ 2^64 := subvalid g.state hit
  rw [source _ valid,current _ valid]
  exact sameWord g.state hit (fun _ => bank.input g (by simp [Buffers.inputs]))

theorem Installed.headers (bank : Installed p b m t slots) (g : Geometry p b)
    {prior live : Word} (source : ∀ v : Address, v.toNat+8 ≤ 2^64 → prior v = wordView m v)
    (current : ∀ v : Address, v.toNat+8 ≤ 2^64 → live v = wordView t v) :
    SameHeaders (readerKey p b fit) (metadata live b.arena) (metadata prior b.arena) := by
  intro link hdr
  have bound : link + 16 ≤ b.q.arena := hdr.2.2
  rw [metadata,metadata,bank.inArena g source current (i := link) (by omega),
    bank.inArena g source current (i := link+8) (by omega)]

def readerAnswer (b : Buffers) (fit : representable b.q) (m : Bytes) :=
  StreamRead.reference (readRequest b.q fit (plan b.q fit)) b.q.queue
    (metadata (wordView m) b.arena) (fun i => m (address b.arena i).toNat)

theorem Installed.originalPayload (bank : Installed p b m t slots) (g : Geometry p b)
    {live : Word} (current : ∀ v : Address, v.toNat+8 ≤ 2^64 → live v = wordView t v) :
    StreamRead.reference (readRequest b.q fit (plan b.q fit)) b.q.queue
      (metadata live b.arena) (fun i => t (address b.arena i).toNat) = readerAnswer b fit m := by
  apply (bank.headers (fit := fit) g (prior := wordView m) (fun _ _ => rfl) current).result
  intro i hi
  exact bank.input g (r := b.state) (by simp [Buffers.inputs])
    (offset_in g.state (Quic.StreamFrame.Registered.includes (Nat.le_refl b.state.size)) hi)

end Quic.StreamFrame.Registered
