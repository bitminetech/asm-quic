import Proofs.QuicOnClientHelloDisclosure

namespace Quic.OnClientHello.Example
open TPRead (Wire)
open TPRead.Example (peer distinct_ids initial)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def params (x : UInt8) : Wire := [0,57,0,3,15,1,x]
def entry (x : UInt8) : Wire := [0,29,0,32] ++ List.replicate 32 x
def keys (x : UInt8) : Wire := [0,51,0,38,0,36] ++ entry x ++ params x
def names (x : UInt8) : Wire := [0,16,0,9,0,7,6] ++ AlpnLibp2p.protocol ++ keys x
def sigs (x : UInt8) : Wire := [0,13,0,4,0,2,4,3] ++ names x
def block (x : UInt8) : Wire := [0,43,0,3,2,3,4] ++ sigs x
def headBytes (n : Nat) : Wire := [0,2,19,1,1,0,0,UInt8.ofNat n]
def message (x : UInt8) : Wire :=
  [3,3] ++ List.replicate 32 x ++ [0] ++ headBytes 77 ++ block x
def before : State := ⟨initial,none⟩

theorem framed (x : UInt8) : Prefix (message x) 2 [19,1] (block x) := by
  exact .read (wire := message x) (n := 2) (exts := block x) (xs := List.replicate 32 x ++ [0] ++ headBytes 77 ++ block x)
    (ys := headBytes 77 ++ block x) (body := [19,1,1,0,0,77] ++ block x)
    (zs := [0,0,77] ++ block x) (tail := [0,77] ++ block x)
    rfl rfl rfl (by simp) rfl rfl rfl

theorem distinct : PublicMessage (peer 1) (peer 2) (message 1) (message 2) := by
  apply PublicMessage.body (framed 1) (framed 2)
  refine .next (tag := 43) (u := [2,3,4]) (v := [2,3,4]) (a := sigs 1) (b := sigs 2)
    rfl rfl rfl (.common (by decide) rfl) ?_
  refine .next (tag := 13) (u := [0,2,4,3]) (v := [0,2,4,3]) (a := names 1) (b := names 2)
    rfl rfl rfl (.common (by decide) rfl) ?_
  refine .next (tag := 16) (u := [0,7,6] ++ AlpnLibp2p.protocol)
    (v := [0,7,6] ++ AlpnLibp2p.protocol) (a := keys 1) (b := keys 2)
    rfl rfl rfl (.common (by decide) rfl) ?_
  refine .next (tag := 51) (u := [0,36] ++ entry 1) (v := [0,36] ++ entry 2)
    (a := params 1) (b := params 2) rfl rfl rfl
    (.keys (a := entry 1) (b := entry 2) rfl rfl rfl ?_) ?_
  · exact .next (tag := 29) (u := List.replicate 32 1) (v := List.replicate 32 2)
      (a := []) (b := []) rfl rfl rfl (.stop rfl rfl rfl rfl)
  exact .next (tag := 57) (u := [15,1,1]) (v := [15,1,2]) (a := []) (b := [])
    rfl rfl rfl (.params rfl distinct_ids.2.1) (.stop rfl rfl rfl rfl)

theorem accepted : message 1 ≠ message 2 ∧
    reference (peer 1) false before (message 1) = (0,⟨initial,some (.accept ⟨29,81,32⟩)⟩) ∧
    reference (peer 2) false before (message 2) = (0,⟨initial,some (.accept ⟨29,81,32⟩)⟩) := by
  decide +kernel

end Quic.OnClientHello.Example
