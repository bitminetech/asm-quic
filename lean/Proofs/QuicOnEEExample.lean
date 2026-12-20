import Proofs.QuicOnEEPublic

namespace Quic.OnEE.Example
open TPRead (Wire)
open TPRead.Example (context wire initial token_public)

def protocol : Wire := [0,7,6] ++ AlpnLibp2p.protocol
def alpn : Wire := [0,16,0,9] ++ protocol
def params (b : UInt8) : Wire := [0,57,0,22] ++ wire b
def message (b : UInt8) : Wire := [0,39] ++ params b ++ alpn

theorem tokens : PublicMessage context context (message 0) (message 255) ∧
    reference context initial (message 0) = (0,⟨{},some (List.replicate 16 0),0⟩) ∧
    reference context initial (message 255) = (0,⟨{},some (List.replicate 16 255),0⟩) := by
  refine ⟨.body (n := 39) (xs := params 0 ++ alpn) (ys := params 255 ++ alpn)
    rfl rfl rfl (fun _ => ?_), ?_⟩
  · exact .next (tag := 57) (v := wire 0) (w := wire 255) (xs := alpn) (ys := alpn)
      rfl rfl rfl (by decide) (fun _ => token_public.1)
      (.next (tag := 16) (v := protocol) (w := protocol) (xs := []) (ys := [])
        rfl rfl rfl (fun _ => rfl) (by intro h; contradiction) (.stop rfl rfl rfl rfl))
  · decide +kernel

theorem late_errors (b : UInt8) :
    reference context initial ([0,26] ++ params b) = (noALPN,initial) ∧
    reference context initial ([0,40] ++ params b ++ alpn ++ [0]) = (malformed,initial) ∧
    reference context initial ([0,65] ++ params b ++ alpn ++ params b) = (malformed,initial) ∧
    reference context initial ([0,52] ++ params b ++ alpn ++ alpn) = (malformed,initial) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Quic.OnEE.Example
